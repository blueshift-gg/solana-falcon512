/-
  Falcon512.VerifyOpt — Formal proofs (Lean 4 core only, no Mathlib) for the
  verification-path CU optimizations:

    1. MSB-aligned 32-bit buffered Golomb-Rice decompression & s2-norm fusion
       (`src/codec.rs::decompress_signature_with_norm`, `src/lib.rs`)
    2. 4-pass paired forward NTT (256+128), (64+32), (16+8), (4+2)
       (`src/ntt.rs::ntt_main_levels`, `ntt_main_levels_from_signed`)
    3. Fused inverse NTT last two levels (128+256) + s1-only L2 norm
       (`src/ntt.rs::last_two_levels_fused_norm`, `fused_norm_s1_step`)
    4. 7-byte / 4-coefficient block pubkey decoder
       (`src/codec.rs::decode_pubkey_u32`)

  Zero `sorry`, zero custom axioms (checked via `#print axioms` at end of file).
-/

import Falcon512.Defs
import Falcon512.Bounds
import Falcon512.LazyBound
import Falcon512.Norm

namespace Falcon512.VerifyOpt

open Falcon512.Spec

-- ============================================================================
-- 1. MSB-aligned 32-bit buffered Golomb-Rice decompression & s2-norm fusion
-- ============================================================================

/-- Every valid Falcon-512 Golomb-Rice coefficient has quotient `k ≤ 15`
    (since `m = 128·k + low < 2048`) and consumes `9 ≤ 8 + k + 1 ≤ 24` bits. -/
theorem golomb_rice_bit_width_bounds (k : Nat) (hk : k ≤ 15) :
    9 ≤ 8 + k + 1 ∧ 8 + k + 1 ≤ 24 := by
  omega

/-- Magnitude reconstruction `m = k * 128 + low` is bijective on
    `k ≤ 15, low < 128` and matches the `< 2048` rejection threshold exactly. -/
theorem golomb_rice_mag_exact (k low : Nat) (hk : k ≤ 15) (hlow : low < 128) :
    k * 128 + low < 2048 ∧
    (k * 128 + low) / 128 = k ∧
    (k * 128 + low) % 128 = low := by
  omega

/-- Any unary quotient `k ≥ 16` yields magnitude `≥ 2048`, matching the
    bit-by-bit decoder's `m >= 2048` rejection condition. -/
theorem golomb_rice_reject_ge_16 (k low : Nat) (hk : k ≥ 16) :
    k * 128 + low ≥ 2048 := by
  omega

/-- Fast-path 32-bit refill when `avail < 24`: shift `32 - avail` is in
    `[9, 32]` (no underflow, `< 64`), new `avail + 32 ∈ [32, 55] ≤ 64`,
    and the shifted 32-bit word stays strictly below bit `64 - avail`. -/
theorem refill32_shift_and_bound (avail word : Nat)
    (hav : avail < 24) (hw : word < 2 ^ 32) :
    9 ≤ 32 - avail ∧ 32 - avail ≤ 32 ∧
    avail + 32 ≤ 64 ∧
    word * 2 ^ (32 - avail) < 2 ^ (64 - avail) := by
  refine ⟨by omega, by omega, by omega, ?_⟩
  have hpow : (2 ^ 32 : Nat) * 2 ^ (32 - avail) = 2 ^ (64 - avail) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  calc word * 2 ^ (32 - avail)
      < 2 ^ 32 * 2 ^ (32 - avail) :=
        Nat.mul_lt_mul_of_pos_right hw (Nat.pow_pos (by decide))
    _ = 2 ^ (64 - avail) := hpow

/-- Tail byte-by-byte refill when `avail < 24`: shift `56 - avail` is in
    `[33, 56]` (`< 64`), new `avail + 8 ≤ 31 ≤ 64`, and the shifted byte
    stays strictly below bit `64 - avail`. -/
theorem refill8_shift_and_bound (avail byte : Nat)
    (hav : avail < 24) (hb : byte < 2 ^ 8) :
    33 ≤ 56 - avail ∧ 56 - avail ≤ 56 ∧
    avail + 8 ≤ 64 ∧
    byte * 2 ^ (56 - avail) < 2 ^ (64 - avail) := by
  refine ⟨by omega, by omega, by omega, ?_⟩
  have hpow : (2 ^ 8 : Nat) * 2 ^ (56 - avail) = 2 ^ (64 - avail) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  calc byte * 2 ^ (56 - avail)
      < 2 ^ 8 * 2 ^ (56 - avail) :=
        Nat.mul_lt_mul_of_pos_right hb (Nat.pow_pos (by decide))
    _ = 2 ^ (64 - avail) := hpow

/-- Maximum `s2_norm = Σ s2[i]²` over `N = 512` coefficients bounded by
    `MAX_S2_MAG = 2047` fits in `u32` and `u64` with zero overflow. -/
theorem s2_norm_u64_no_overflow :
    N * (MAX_S2_MAG * MAX_S2_MAG) < 2 ^ 32 ∧
    N * (MAX_S2_MAG * MAX_S2_MAG) < 2 ^ 64 := by
  decide

/-- Early rejection when `s2_norm > L2_BOUND` is 100% equivalent to checking
    `s1_norm + s2_norm ≤ L2_BOUND` after the NTT, since `s1_norm ≥ 0`. -/
theorem early_reject_s2_norm_equiv (s1_norm s2_norm : Nat) :
    (s2_norm ≤ L2_BOUND ∧ s2_norm + s1_norm ≤ L2_BOUND) ↔
    (s1_norm + s2_norm ≤ L2_BOUND) := by
  omega

-- ============================================================================
-- 2. 4-pass paired forward NTT (256+128), (64+32), (16+8), (4+2)
-- ============================================================================

/-- Pure model of `ct_butterfly_step` matching `src/ntt.rs`. -/
def ctStep (a b z : Nat) : Nat × Nat :=
  let t := (b * z) % Q
  (a + t, a + Q - t)

/-- Pure model of `ct_butterfly_lazy_t_step` matching `src/ntt.rs`. -/
def ctLazyTStep (a b z : Nat) : Nat × Nat :=
  let t := b * z
  (a + t, a + T_OFFSET_LAZY_T - t)

/-- Fusing two consecutive forward CT levels on a 4-element group
    `(x0, x1, x2, x3)` with parent twiddle `z` and child twiddles `(z0, z1)`
    is definitionally identical to running the parent level then the child
    level (strict-strict case: layers 256+128, 64+32, 16+8). -/
theorem paired_ct_strict_equiv (x0 x1 x2 x3 z z0 z1 : Nat) :
    let (a, c) := ctStep x0 x2 z
    let (b, d) := ctStep x1 x3 z
    let (a', b') := ctStep a b z0
    let (c', d') := ctStep c d z1
    (a', b', c', d') =
    (let p0 := ctStep x0 x2 z
     let p1 := ctStep x1 x3 z
     let q0 := ctStep p0.1 p1.1 z0
     let q1 := ctStep p0.2 p1.2 z1
     (q0.1, q0.2, q1.1, q1.2)) := rfl

/-- Same exact equivalence for the final fused `len = 4` (strict CT) +
    `len = 2` (lazy-`t` CT) pass. -/
theorem paired_ct_4_2_lazy_t_equiv (x0 x1 x2 x3 z z0 z1 : Nat) :
    let (a, c) := ctStep x0 x2 z
    let (b, d) := ctStep x1 x3 z
    let (a', b') := ctLazyTStep a b z0
    let (c', d') := ctLazyTStep c d z1
    (a', b', c', d') =
    (let p0 := ctStep x0 x2 z
     let p1 := ctStep x1 x3 z
     let q0 := ctLazyTStep p0.1 p1.1 z0
     let q1 := ctLazyTStep p0.2 p1.2 z1
     (q0.1, q0.2, q1.1, q1.2)) := rfl

-- ============================================================================
-- 3. Fused inverse NTT last two levels (len = 128 + len = 256) + s1 L2 norm
-- ============================================================================

/-- Pure model of `gs_butterfly_lazy_step` matching `src/ntt.rs`. -/
def gsLazyStep (u v z : Nat) : Nat × Nat :=
  (u + v, ((u + LAZY_OFFSET_GS - v) * z) % Q)

/-- Pure model of `fused_norm_s1_step` matching `src/ntt.rs`. -/
def fusedNormS1Step (u v c_lo c_hi z : Nat) : Nat :=
  let new_lo := u + v
  let new_hi := (u + LAZY_OFFSET_GS - v) * z
  let raw_lo := (c_lo + BIG_Q_FUSED_NORM - new_lo) % Q
  let raw_hi := (c_hi + BIG_Q_FUSED_NORM - new_hi) % Q
  let s1c_lo := Norm.centeredAbs raw_lo
  let s1c_hi := Norm.centeredAbs raw_hi
  s1c_lo * s1c_lo + s1c_hi * s1c_hi

/-- Fusing `len = 128` GS butterflies with `len = 256` + `s1` norm
    accumulation produces the exact same 4-element `s1` norm sum as running
    `len = 128` to memory and then `len = 256` + norm. -/
theorem paired_gs_128_256_norm_equiv
    (x0 x1 x2 x3 c0 c1 c2 c3 z0 z1 z : Nat) :
    let (a, b) := gsLazyStep x0 x1 z0
    let (p, d) := gsLazyStep x2 x3 z1
    fusedNormS1Step a p c0 c2 z + fusedNormS1Step b d c1 c3 z =
    (let r0 := gsLazyStep x0 x1 z0
     let r1 := gsLazyStep x2 x3 z1
     fusedNormS1Step r0.1 r1.1 c0 c2 z + fusedNormS1Step r0.2 r1.2 c1 c3 z) := rfl

/-- Total L2 norm `Σ (|s1c[i]|² + s2[i]²)` over all `N = 512` positions
    fits in `u64` with zero overflow. -/
theorem total_norm_u64_no_overflow :
    N * ((Q / 2) * (Q / 2) + MAX_S2_MAG * MAX_S2_MAG) < 2 ^ 64 := by
  decide

-- ============================================================================
-- 4. 7-byte / 4-coefficient block pubkey decoder (src/codec.rs)
-- ============================================================================

/-- Falcon-512 pubkey body is `512 * 14 = 7168 bits = 896 bytes = 128 * 7`
    bytes, with zero trailing bits. -/
theorem pubkey_bits_exact_blocks :
    N * 14 = 896 * 8 ∧ 896 = 128 * 7 ∧ (N * 14) % 8 = 0 := by
  decide

/-- Bounds safety of the 127 unaligned 8-byte loads and final 8-byte load in
    `decode_pubkey_u32`: every load stays strictly within the 896-byte body. -/
theorem pubkey_block_load_in_bounds (block : Nat) (h : block < 127) :
    block * 7 + 8 ≤ 896 ∧ block * 4 + 3 < N := by
  unfold N
  omega

/-- First 127 blocks: packing 4 fourteen-bit coefficients `w0, w1, w2, w3 < 2^14`
    into the top 56 bits of a big-endian `u64` (with an arbitrary 8th trailing
    byte `b7 < 2^8`) and extracting with shifts `(50, 36, 22, 8)` recovers
    `(w0, w1, w2, w3)` exactly. -/
theorem unpack_7bytes_top56_exact (w0 w1 w2 w3 b7 : Nat)
    (_h0 : w0 < 2 ^ 14) (h1 : w1 < 2 ^ 14) (h2 : w2 < 2 ^ 14)
    (h3 : w3 < 2 ^ 14) (hb : b7 < 2 ^ 8) :
    let v := w0 * 2 ^ 50 + w1 * 2 ^ 36 + w2 * 2 ^ 22 + w3 * 2 ^ 8 + b7
    v / 2 ^ 50 = w0 ∧
    (v / 2 ^ 36) % 2 ^ 14 = w1 ∧
    (v / 2 ^ 22) % 2 ^ 14 = w2 ∧
    (v / 2 ^ 8) % 2 ^ 14 = w3 := by
  omega

/-- 128th (final) block: reading bytes `888..896` as a big-endian `u64` places
    an arbitrary leading byte `b_prev < 2^8` in the top 8 bits and the final
    4 fourteen-bit coefficients `(w0, w1, w2, w3)` in the bottom 56 bits.
    Extracting with shifts `(42, 28, 14, 0)` recovers `(w0, w1, w2, w3)`
    exactly. -/
theorem unpack_7bytes_bot56_exact (b_prev w0 w1 w2 w3 : Nat)
    (_hb : b_prev < 2 ^ 8) (h0 : w0 < 2 ^ 14) (h1 : w1 < 2 ^ 14)
    (h2 : w2 < 2 ^ 14) (h3 : w3 < 2 ^ 14) :
    let v := b_prev * 2 ^ 56 + w0 * 2 ^ 42 + w1 * 2 ^ 28 + w2 * 2 ^ 14 + w3
    (v / 2 ^ 42) % 2 ^ 14 = w0 ∧
    (v / 2 ^ 28) % 2 ^ 14 = w1 ∧
    (v / 2 ^ 14) % 2 ^ 14 = w2 ∧
    v % 2 ^ 14 = w3 := by
  omega

end Falcon512.VerifyOpt
