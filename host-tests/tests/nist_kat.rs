//! Official NIST known-answer tests for Falcon-512.
//!
//! `vectors/falcon512-KAT.rsp` is `KAT/falcon512-KAT.rsp` from the round-3
//! submission package <https://falcon-sign.info/falcon-round3.zip> (the
//! original file's sha256 is
//! `dd75c946fdedef4ec46a2bee7e10c65c9126f1a839b9ced6921fd45f7354b5cd`) with the
//! `seed`, `sk` and `msg` lines removed, since `sm` already holds the message.
//! 100 cases, messages of 33 to 3300 bytes.
//!
//! Each `sm` is the NIST `crypto_sign` output:
//!   sig_len (2 bytes, big-endian) || nonce[40] || msg || 0x29 || comp(s2)
//! where `sig_len` counts the 0x29 header and `comp(s2)`. The detached form
//! this crate verifies is `0x39 || nonce || comp(s2)`, zero-padded to 666
//! bytes, the same split PQClean's `crypto_sign_open` makes.

use solana_falcon512::{
    FALCON_512_PUBKEY_LEN, FALCON_512_SIGNATURE_LEN, Falcon512Pubkey, Falcon512Signature,
};

const NONCE_LEN: usize = 40;

struct Kat {
    count: usize,
    msg: Vec<u8>,
    pk: [u8; FALCON_512_PUBKEY_LEN],
    sig: [u8; FALCON_512_SIGNATURE_LEN],
}

fn hex(s: &str) -> Vec<u8> {
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

fn kat(count: usize, mlen: usize, pk: &[u8], sm: &[u8]) -> Kat {
    let sig_len = u16::from_be_bytes([sm[0], sm[1]]) as usize;
    let nonce = &sm[2..2 + NONCE_LEN];
    let msg = &sm[2 + NONCE_LEN..2 + NONCE_LEN + mlen];
    let esig = &sm[2 + NONCE_LEN + mlen..];
    assert_eq!(esig.len(), sig_len, "count {count}: sig_len");
    assert_eq!(esig[0], 0x29, "count {count}: sm signature header");

    let comp = &esig[1..];
    let mut sig = [0u8; FALCON_512_SIGNATURE_LEN];
    sig[0] = 0x39;
    sig[1..1 + NONCE_LEN].copy_from_slice(nonce);
    sig[1 + NONCE_LEN..1 + NONCE_LEN + comp.len()].copy_from_slice(comp);

    Kat {
        count,
        msg: msg.to_vec(),
        pk: pk.try_into().unwrap(),
        sig,
    }
}

fn kats() -> Vec<Kat> {
    let mut out = Vec::new();
    let (mut count, mut mlen, mut pk) = (None, None, None);
    for line in include_str!("vectors/falcon512-KAT.rsp").lines() {
        let Some((key, value)) = line.split_once(" = ") else {
            continue;
        };
        match key {
            "count" => count = Some(value.parse().unwrap()),
            "mlen" => mlen = Some(value.parse().unwrap()),
            "pk" => pk = Some(hex(value)),
            "smlen" => {}
            "sm" => out.push(kat(
                count.take().unwrap(),
                mlen.take().unwrap(),
                &pk.take().unwrap(),
                &hex(value),
            )),
            _ => panic!("unexpected KAT field {key}"),
        }
    }
    out
}

#[test]
fn nist_round3_kat() {
    let kats = kats();
    assert_eq!(kats.len(), 100);

    for kat in &kats {
        let pubkey = Falcon512Pubkey::<false>::from_bytes(kat.pk);
        let prepared = pubkey.try_prepare_pubkey().unwrap();
        let sig = Falcon512Signature::from_bytes(kat.sig);

        assert!(sig.verify(&kat.msg, &pubkey), "count {}: verify", kat.count);
        assert!(
            sig.verify_with_prepared(&kat.msg, &prepared),
            "count {}: verify_with_prepared",
            kat.count
        );

        let mut msg = kat.msg.clone();
        msg[0] ^= 1;
        assert!(
            !sig.verify(&msg, &pubkey),
            "count {}: flipped message bit",
            kat.count
        );
    }
}
