//! Compatibility tests documenting the boundary between original Falcon v1.2
//! (`SHAKE256(nonce || msg)`, implemented by this crate) and caller-side
//! public-key binding (`pk || msg` / `domain || pk || msg`), which models the
//! verifier-visible difference planned for NIST FIPS 206 / FN-DSA
//! (ePrint 2024/1769).

use pqcrypto_falcon::falcon512;
use pqcrypto_traits::sign::{DetachedSignature, PublicKey, SecretKey};
use solana_falcon512::{
    FALCON_512_PUBKEY_LEN, FALCON_512_SIGNATURE_LEN, Falcon512Pubkey, Falcon512Signature,
};
use std::path::PathBuf;

fn load_fixture_keypair() -> (falcon512::PublicKey, falcon512::SecretKey) {
    let dir: PathBuf = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .join("program/tests/fixtures");
    let pk_bytes = std::fs::read(dir.join("falcon.pk")).unwrap();
    let sk_bytes = std::fs::read(dir.join("falcon.sk")).unwrap();
    let pk = falcon512::PublicKey::from_bytes(&pk_bytes).unwrap();
    let sk = falcon512::SecretKey::from_bytes(&sk_bytes).unwrap();
    (pk, sk)
}

fn sign_padded(msg: &[u8], sk: &falcon512::SecretKey) -> Falcon512Signature {
    let sig = falcon512::detached_sign(msg, sk);
    let sig_bytes = sig.as_bytes();
    assert!(sig_bytes.len() <= FALCON_512_SIGNATURE_LEN);
    let mut padded = [0u8; FALCON_512_SIGNATURE_LEN];
    padded[..sig_bytes.len()].copy_from_slice(sig_bytes);
    Falcon512Signature::from(padded)
}

fn pubkey_from_pqclean(pk: &falcon512::PublicKey) -> Falcon512Pubkey<false> {
    let mut pk_arr = [0u8; FALCON_512_PUBKEY_LEN];
    pk_arr.copy_from_slice(pk.as_bytes());
    Falcon512Pubkey::<false>::from(pk_arr)
}

#[test]
fn falcon_v12_verifies_raw_message_and_rejects_pk_prefixed_input() {
    let (pk, sk) = load_fixture_keypair();
    let pubkey = pubkey_from_pqclean(&pk);
    let prepared = pubkey.try_prepare_pubkey().expect("valid fixture pubkey");

    let msg = b"falcon-512 v1.2 raw message";
    let sig = sign_padded(msg, &sk);

    // Original Falcon v1.2: hash_to_point digests SHAKE256(nonce || msg).
    assert!(sig.verify(msg, &pubkey));
    assert!(sig.verify_with_prepared(msg, &prepared));

    // A verifier passing pk || msg (FN-DSA-style key binding) must reject a
    // signature produced over raw msg.
    let mut pk_bound = Vec::with_capacity(pk.as_bytes().len() + msg.len());
    pk_bound.extend_from_slice(pk.as_bytes());
    pk_bound.extend_from_slice(msg);

    assert!(!sig.verify(&pk_bound, &pubkey));
    assert!(!sig.verify_with_prepared(&pk_bound, &prepared));
}

#[test]
fn caller_side_pk_domain_separation_verifies_and_rejects_raw_message() {
    let (pk, sk) = load_fixture_keypair();
    let pubkey = pubkey_from_pqclean(&pk);
    let prepared = pubkey.try_prepare_pubkey().expect("valid fixture pubkey");

    let msg = b"falcon-512 key-bound payload";
    let mut pk_bound = Vec::with_capacity(pk.as_bytes().len() + msg.len());
    pk_bound.extend_from_slice(pk.as_bytes());
    pk_bound.extend_from_slice(msg);

    let sig = sign_padded(&pk_bound, &sk);

    // Both direct and prepared paths accept the pk || msg preimage.
    assert!(sig.verify(&pk_bound, &pubkey));
    assert!(sig.verify_with_prepared(&pk_bound, &prepared));

    // Passing only the raw message must fail (records the v1.2 vs key-bound boundary).
    assert!(!sig.verify(msg, &pubkey));
    assert!(!sig.verify_with_prepared(msg, &prepared));

    // Swapping the bound pubkey prefix to another key must also fail.
    let (other_pk, _) = falcon512::keypair();
    let mut wrong_pk_bound = Vec::with_capacity(other_pk.as_bytes().len() + msg.len());
    wrong_pk_bound.extend_from_slice(other_pk.as_bytes());
    wrong_pk_bound.extend_from_slice(msg);

    assert!(!sig.verify(&wrong_pk_bound, &pubkey));
    assert!(!sig.verify_with_prepared(&wrong_pk_bound, &prepared));
}

#[test]
fn caller_side_domain_tag_and_pk_blocks_cross_protocol_replay() {
    let (pk, sk) = load_fixture_keypair();
    let pubkey = pubkey_from_pqclean(&pk);
    let prepared = pubkey.try_prepare_pubkey().expect("valid fixture pubkey");

    let msg = b"authorize-transfer:100";
    let mut proto_a = Vec::new();
    proto_a.extend_from_slice(b"solana-falcon512:proto-a:v1:");
    proto_a.extend_from_slice(pk.as_bytes());
    proto_a.extend_from_slice(msg);

    let mut proto_b = Vec::new();
    proto_b.extend_from_slice(b"solana-falcon512:proto-b:v1:");
    proto_b.extend_from_slice(pk.as_bytes());
    proto_b.extend_from_slice(msg);

    let sig = sign_padded(&proto_a, &sk);

    assert!(sig.verify(&proto_a, &pubkey));
    assert!(sig.verify_with_prepared(&proto_a, &prepared));
    assert!(!sig.verify(&proto_b, &pubkey));
    assert!(!sig.verify_with_prepared(&proto_b, &prepared));
    assert!(!sig.verify(msg, &pubkey));
    assert!(!sig.verify_with_prepared(msg, &prepared));
}
