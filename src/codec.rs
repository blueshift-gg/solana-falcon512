use crate::{N, Q};
use solana_shake::Shake;

pub fn decode_pubkey_u32(buf: &[u8], h: &mut [u32; N]) -> bool {
    // 512 × 14 = 7,168 bits = 896 bytes = 128 × 7-byte blocks, with zero
    // trailing bits. Each 7-byte big-endian block unpacks directly into 4
    // fourteen-bit coefficients with constant shifts and no bit-counter.
    const PUBKEY_BODY_LEN: usize = (N * 14) / 8;
    if buf.len() < PUBKEY_BODY_LEN {
        return false;
    }
    let ptr = buf.as_ptr();
    let q = Q;
    // First 127 blocks: reading 8 bytes at `7 * block` stays within 896 bytes
    // (max offset 7 * 126 + 8 = 890 <= 896). The 56 block bits occupy the top
    // 56 bits of the big-endian u64.
    let mut block = 0usize;
    while block < (N / 4) - 1 {
        let off = block * 7;
        let out = block * 4;
        unsafe { core::hint::assert_unchecked(out + 3 < N) };
        // SAFETY: `off + 8 <= 890 <= PUBKEY_BODY_LEN <= buf.len()`.
        let v = u64::from_be(unsafe { (ptr.add(off) as *const u64).read_unaligned() });
        let w0 = (v >> 50) as u32;
        let w1 = ((v >> 36) & 0x3FFF) as u32;
        let w2 = ((v >> 22) & 0x3FFF) as u32;
        let w3 = ((v >> 8) & 0x3FFF) as u32;
        if w0 >= q || w1 >= q || w2 >= q || w3 >= q {
            return false;
        }
        h[out] = w0;
        h[out + 1] = w1;
        h[out + 2] = w2;
        h[out + 3] = w3;
        block += 1;
    }
    // Final block (bytes 889..896): read the last 8 bytes (888..896) as a
    // big-endian u64; the 56 block bits sit in the bottom 56 bits.
    // SAFETY: `PUBKEY_BODY_LEN = 896 >= 8` and `buf.len() >= 896`.
    let v = u64::from_be(unsafe { (ptr.add(PUBKEY_BODY_LEN - 8) as *const u64).read_unaligned() });
    let w0 = ((v >> 42) & 0x3FFF) as u32;
    let w1 = ((v >> 28) & 0x3FFF) as u32;
    let w2 = ((v >> 14) & 0x3FFF) as u32;
    let w3 = (v & 0x3FFF) as u32;
    if w0 >= q || w1 >= q || w2 >= q || w3 >= q {
        return false;
    }
    h[N - 4] = w0;
    h[N - 3] = w1;
    h[N - 2] = w2;
    h[N - 1] = w3;
    true
}

/// Leading-zero count of a `u8` (8 for 0), used for O(1) unary quotient
/// decoding in Golomb-Rice decompression without relying on a hardware CLZ
/// instruction (SBF lowers `u64::leading_zeros` to a multi-instruction
/// software routine).
const CLZ8: [u8; 256] = {
    let mut table = [0u8; 256];
    let mut i = 0usize;
    while i < 256 {
        table[i] = (i as u8).leading_zeros() as u8;
        i += 1;
    }
    table
};

/// Decode one Golomb-Rice-encoded `s2` coefficient from `buf`, advancing the
/// shared bit-stream state (`acc`, `acc_len`, `idx_in`). Returns `None` on any
/// rejection (buffer exhausted, magnitude ≥ 2048, or sign-with-zero
/// malleability) and `Some(v)` with `-2047 ≤ v ≤ 2047` on success.
///
/// `#[inline(always)]` so the SBF codegen of the outer loop is unchanged from
/// the pre-extraction version — the helper exists for Kani-targetable
/// verification, not as a function-call boundary at runtime. Precondition:
/// `*acc_len <= 7` (caller maintains this between calls).
#[cfg(any(test, kani))]
#[inline(always)]
pub(crate) fn decompress_one_coeff(
    buf: &[u8],
    acc: &mut u64,
    acc_len: &mut u64,
    idx_in: &mut usize,
) -> Option<i16> {
    if *idx_in >= buf.len() {
        return None;
    }
    *acc = (*acc << 8) | buf[*idx_in] as u64;
    *idx_in += 1;
    let b = *acc >> *acc_len;
    let s = b & 128;
    let mut m: u64 = b & 127;
    loop {
        if *acc_len == 0 {
            if *idx_in >= buf.len() {
                return None;
            }
            *acc = (*acc << 8) | buf[*idx_in] as u64;
            *idx_in += 1;
            *acc_len = 8;
        }
        *acc_len -= 1;
        if ((*acc >> *acc_len) & 1) != 0 {
            break;
        }
        m += 128;
        if m >= 2048 {
            return None;
        }
    }
    if s != 0 && m == 0 {
        return None;
    }
    // m ∈ [0, 2047], fits in i16 unsigned-positive — the i16 negation
    // path is safe (no overflow at i16::MIN). Avoiding the i32 detour
    // keeps the SBF compiler from emitting `lsh 0x20 ; rsh 0x20` u32
    // truncation pairs around the negate.
    let m_i16 = m as i16;
    Some(if s != 0 { -m_i16 } else { m_i16 })
}

/// Decompress a Golomb-Rice-encoded `s2` polynomial into `s2` and return its
/// squared L2 norm `Σ s2[i]²`, or `None` on any malformed/non-canonical input.
///
/// Uses an MSB-aligned 64-bit bit buffer refilled 32 bits at a time:
/// - Invariant: the top `avail` bits of `bits` hold the next `avail` unread
///   bits from `buf[..idx_in]`, and the bottom `64 - avail` bits are zero.
/// - Every valid Falcon-512 coefficient consumes between 9 and 24 bits
///   (1 sign + 7 low + at most 15 unary zero bits + 1 stop bit), so a single
///   32-bit refill when `avail < 24` guarantees the entire coefficient fits
///   without an inner refill branch.
/// - Trailing residual bits in the last partially consumed byte *and* any
///   already-buffered trailing bytes both sit in `bits`, so `bits != 0`
///   rejects non-zero padding in one check before the 8-byte tail scan.
#[inline(always)]
pub(crate) fn decompress_signature_with_norm(buf: &[u8], s2: &mut [i16; N]) -> Option<u64> {
    let mut bits: u64 = 0;
    let mut avail: u64 = 0;
    let mut idx_in = 0usize;
    let mut s2_norm: u64 = 0;
    let buf_len = buf.len();
    let buf_ptr = buf.as_ptr();

    for u in s2.iter_mut().take(N) {
        if avail < 24 {
            if idx_in + 4 <= buf_len {
                // SAFETY: `idx_in + 4 <= buf_len` and `buf_ptr` is valid for
                // `buf_len` bytes. Unaligned u32 loads are supported on SBF.
                let word =
                    u32::from_be(unsafe { (buf_ptr.add(idx_in) as *const u32).read_unaligned() });
                bits |= (word as u64) << (32 - avail);
                avail += 32;
                idx_in += 4;
            } else {
                while avail < 24 && idx_in < buf_len {
                    // SAFETY: `idx_in < buf_len`.
                    let byte = unsafe { *buf_ptr.add(idx_in) };
                    bits |= (byte as u64) << (56 - avail);
                    avail += 8;
                    idx_in += 1;
                }
            }
        }
        if avail < 9 {
            return None;
        }
        let b = bits >> 56;
        bits <<= 8;
        avail -= 8;
        let s = b & 128;
        let low = b & 127;

        let m = if (bits as i64) < 0 {
            // Fast path (k = 0): top unary bit is 1. Because avail >= 1 and
            // all bits below the top `avail` bits are 0, bit 63 being 1 is
            // guaranteed to be an unread stream bit.
            bits <<= 1;
            avail -= 1;
            if s != 0 && low == 0 {
                return None;
            }
            low
        } else {
            let top = (bits >> 56) as usize;
            let k = if top != 0 {
                CLZ8[top] as u64
            } else {
                8 + CLZ8[((bits >> 48) & 0xFF) as usize] as u64
            };
            if k >= 16 || k >= avail {
                return None;
            }
            let shift = k + 1;
            bits <<= shift;
            avail -= shift;
            (k << 7) | low
        };

        let m_i16 = m as i16;
        *u = if s != 0 { -m_i16 } else { m_i16 };
        s2_norm += m * m;
    }

    // All remaining unread bits in `bits` (residual bits of the final partial
    // byte plus any already-loaded trailing bytes) must be zero.
    if bits != 0 {
        return None;
    }

    // Verify remaining unbuffered padding bytes are all zero, 8 bytes at a time.
    let mut i = idx_in;
    while i + 8 <= buf_len {
        // SAFETY: `i + 8 <= buf_len` (loop guard) and `buf` is a valid slice.
        // Unaligned u64 read is supported on SBF.
        let chunk = unsafe { (buf_ptr.add(i) as *const u64).read_unaligned() };
        if chunk != 0 {
            return None;
        }
        i += 8;
    }
    while i < buf_len {
        if buf[i] != 0 {
            return None;
        }
        i += 1;
    }
    Some(s2_norm)
}

#[cfg(test)]
#[inline(always)]
pub fn decompress_signature(buf: &[u8], s2: &mut [i16; N]) -> bool {
    decompress_signature_with_norm(buf, s2).is_some()
}

pub fn hash_to_point<const TURBO: bool>(nonce: &[u8], message: &[u8], c: &mut [u16; N]) {
    let mut s = Shake::<256, TURBO>::new();
    s.absorb(nonce);
    s.absorb(message);
    let mut s = s.finalize_with_domain::<0x1f>();

    // SAFETY (cryptographic equivalence with the per-byte squeeze loop):
    //
    // After finalization, a freshly-permuted rate (17 u64 lanes
    // = 136 bytes) is ready to be squeezed. Falcon's `hash_to_point` reads the
    // SHAKE256 output as a stream of bytes and pairs them up big-endian into
    // 16-bit candidates: `w = (byte[2k] << 8) | byte[2k+1]`. With FIPS-202's
    // little-endian-within-lane convention, every (2k, 2k+1) byte pair lives
    // entirely in ONE lane (lane `k/4`, byte offsets `2*(k%4)` and
    // `2*(k%4)+1`) — no candidate ever straddles a lane boundary, since 17
    // lanes × 4 candidates = 68 candidates per rate block.
    //
    // We therefore extract all four candidates per lane in one go and only
    // call `permute()` after exhausting the rate, instead of byte-by-byte
    // shifting + a per-byte rate-boundary check. The rejection sampling
    // (accept iff `w < 5*Q`, then `w % Q`) is byte-for-byte identical to the
    // spec.
    // Running output pointer — advanced once per accepted candidate. Saves the
    // `i*2 + base` address computation (3 SBF instructions) every accept vs an
    // index-based `c[i] = ...` write.
    let c_start = c.as_mut_ptr();
    let c_end = unsafe { c_start.add(N) };
    let mut c_p = c_start;
    'outer: loop {
        // Running lane pointer over the 17 rate lanes. Advancing by `add(1)`
        // (= 8 bytes) per iteration is one SBF instruction; an indexed
        // `rate_lanes()[lane_idx]` is `mov + lsh + mov + add` (4 instructions)
        // even with `assert_unchecked`.
        let lanes = s.rate_lanes().as_ptr();
        let mut lane_p = lanes;
        let lane_end = unsafe { lanes.add(17) };
        while lane_p < lane_end {
            // SAFETY: lane_p < lane_end keeps reads inside the 17-lane rate.
            let lane = unsafe { *lane_p };
            lane_p = unsafe { lane_p.add(1) };
            // Four big-endian u16 candidates packed into this lane. The
            // canonical `from_be_bytes` form lets LLVM-SBF emit a width-mixed
            // sequence (`be16` + `be32` + `be64`) that's tighter than four
            // explicit `be16`s — keep the inner loop indexed (rather than
            // unrolled) so the optimizer sees all four extractions together.
            let bytes = lane.to_le_bytes();
            let pairs: [u32; 4] = [
                u16::from_be_bytes([bytes[0], bytes[1]]) as u32,
                u16::from_be_bytes([bytes[2], bytes[3]]) as u32,
                u16::from_be_bytes([bytes[4], bytes[5]]) as u32,
                u16::from_be_bytes([bytes[6], bytes[7]]) as u32,
            ];
            let mut k = 0;
            while k < 4 {
                let w = pairs[k];
                if w < 5 * Q {
                    // SAFETY: c_p < c_end (else we'd have already exited via
                    // the inner break). c_p stays within the original `c` slice
                    // because each advance happens after an in-bounds write.
                    //
                    // We deliberately store `w` *unreduced* (up to 5·Q-1 ≈ 61k,
                    // which still fits in u16). The L2-norm consumer does a
                    // `(c[i] + big_q - buf[i]) % q` later that absorbs the
                    // un-reduction since `(x mod q) ≡ x mod q` regardless of
                    // whether `x` was already reduced. Saves the `mod q`
                    // per accepted candidate (~512 CU across the whole hash
                    // step).
                    unsafe {
                        *c_p = w as u16;
                        c_p = c_p.add(1);
                    }
                    if c_p == c_end {
                        break 'outer;
                    }
                }
                k += 1;
            }
        }
        s.permute();
    }
}

#[cfg(test)]
#[path = "../internal-tests/codec.rs"]
mod tests;
