use mollusk_svm::Mollusk;
use solana_address::Address;
use solana_instruction::Instruction;

const SIG_LEN: usize = 666;

// Static fixture — fixed (pubkey, signature, message) triple. Fully
// deterministic CU measurement: every test run signs exactly the same bytes
// because the signature is baked into the repo. Regenerate via
// `cargo test --release -p host-tests --test fixtures -- --ignored --nocapture`.
const SIG: [u8; SIG_LEN] = *include_bytes!("fixtures/sample_sig.bin");
const MSG: &[u8] = b"deterministic falcon-512 verify benchmark";

fn build_ix_data(sig: [u8; SIG_LEN], msg: &[u8]) -> Vec<u8> {
    let mut data = Vec::with_capacity(1 + SIG_LEN + msg.len());
    data.push(0);
    data.extend_from_slice(&sig);
    data.extend_from_slice(msg);
    data
}

// `cargo test-sbf` builds the SBF program and sets `SBF_OUT_DIR` to its
// `target/deploy` directory; Mollusk picks the `.so` up from there.
fn make_mollusk() -> (Mollusk, Address) {
    let program_id = Address::new_unique();
    let mollusk = Mollusk::new(&program_id, "../target/deploy/program");
    (mollusk, program_id)
}

#[test]
fn verify_fixed_message() {
    let (mollusk, program_id) = make_mollusk();
    let ix = Instruction {
        program_id,
        accounts: vec![],
        data: build_ix_data(SIG, MSG),
    };
    let result = mollusk.process_instruction(&ix, &[]);
    assert!(
        !result.program_result.is_err(),
        "verify failed: {:?}",
        result.program_result
    );
    println!(
        "verify_fixed_message OK — compute units consumed: {}",
        result.compute_units_consumed
    );
}

#[test]
fn rejects_tampered_message() {
    let (mollusk, program_id) = make_mollusk();
    let mut tampered_msg = MSG.to_vec();
    tampered_msg[0] ^= 0x01;
    let ix = Instruction {
        program_id,
        accounts: vec![],
        data: build_ix_data(SIG, &tampered_msg),
    };
    let result = mollusk.process_instruction(&ix, &[]);
    assert!(
        result.program_result.is_err(),
        "expected failure on tampered msg, got: {:?}",
        result.program_result
    );
}

#[test]
fn rejects_tampered_signature() {
    let (mollusk, program_id) = make_mollusk();
    let mut tampered_sig = SIG;
    // Flip a bit inside the signature payload (past header + nonce).
    tampered_sig[100] ^= 0x01;
    let ix = Instruction {
        program_id,
        accounts: vec![],
        data: build_ix_data(tampered_sig, MSG),
    };
    let result = mollusk.process_instruction(&ix, &[]);
    assert!(
        result.program_result.is_err(),
        "expected failure on tampered sig, got: {:?}",
        result.program_result
    );
}

#[test]
fn verify_turbo_and_reject_cross_mode() {
    let (mollusk, program_id) = make_mollusk();
    let turbo = *include_bytes!("fixtures/turbo_sig.bin");
    for (mode, sig) in [(1, turbo), (0, turbo), (1, SIG)] {
        let mut data = build_ix_data(sig, MSG);
        data[0] = mode;
        let ix = Instruction {
            program_id,
            accounts: vec![],
            data,
        };
        let result = mollusk.process_instruction(&ix, &[]);
        assert_eq!(result.program_result.is_err(), mode != 1 || sig != turbo);
        if mode == 1 && sig == turbo {
            println!(
                "verify_turbo OK — compute units consumed: {}",
                result.compute_units_consumed
            );
        }
    }
}

// Mode 2 prepares the wire pubkey on-chain: the path a program reading keys
// from accounts takes, and the one whose stack use the const-prepared modes
// never exercise.
#[test]
fn verify_with_runtime_prepared_pubkey() {
    let (mollusk, program_id) = make_mollusk();
    let pk = *include_bytes!("fixtures/falcon.pk");
    let mut bad_pk = pk;
    bad_pk[0] ^= 1;
    for (key, sig, ok) in [(pk, SIG, true), (bad_pk, SIG, false)] {
        let mut data = vec![2];
        data.extend_from_slice(&key);
        data.extend_from_slice(&sig);
        data.extend_from_slice(MSG);
        let ix = Instruction {
            program_id,
            accounts: vec![],
            data,
        };
        let result = mollusk.process_instruction(&ix, &[]);
        assert_eq!(result.program_result.is_ok(), ok);
        if ok {
            println!(
                "verify_runtime_prepared OK — compute units consumed: {}",
                result.compute_units_consumed
            );
        }
    }
}

const SIG_32: [u8; SIG_LEN] = *include_bytes!("fixtures/sample_sig_32.bin");
const SIG_256: [u8; SIG_LEN] = *include_bytes!("fixtures/sample_sig_256.bin");
const SIG_1260: [u8; SIG_LEN] = *include_bytes!("fixtures/sample_sig_1260.bin");

fn deterministic_sweep_msg(len: usize) -> Vec<u8> {
    (0..len)
        .map(|i| (i as u8).wrapping_mul(31).wrapping_add(7))
        .collect()
}

fn build_runtime_prepared_ix_data(pk: &[u8], sig: [u8; SIG_LEN], msg: &[u8]) -> Vec<u8> {
    let mut data = Vec::with_capacity(1 + pk.len() + SIG_LEN + msg.len());
    data.push(2);
    data.extend_from_slice(pk);
    data.extend_from_slice(&sig);
    data.extend_from_slice(msg);
    data
}

#[test]
fn verify_multi_length_cu_sweep() {
    let (mollusk, program_id) = make_mollusk();
    let pk = *include_bytes!("fixtures/falcon.pk");

    // (message_len, signature, mode0_max_cu, mode2_max_cu)
    // Upper bounds leave ~5% headroom above measured SBF v0/v3 CUs to catch
    // regressions while tolerating minor LLVM codegen shifts.
    let cases: &[(usize, [u8; SIG_LEN], u64, u64)] = &[
        (32, SIG_32, 185_000, 235_000),
        (256, SIG_256, 205_000, 255_000),
        (1260, SIG_1260, 285_000, 330_000),
    ];

    for &(len, sig, mode0_max_cu, mode2_max_cu) in cases {
        let msg = deterministic_sweep_msg(len);

        // Mode 0: compile-time prepared pubkey (SHAKE256).
        let ix_mode0 = Instruction {
            program_id,
            accounts: vec![],
            data: build_ix_data(sig, &msg),
        };
        let res_mode0 = mollusk.process_instruction(&ix_mode0, &[]);
        assert!(
            !res_mode0.program_result.is_err(),
            "mode 0 verify failed for {len} B msg: {:?}",
            res_mode0.program_result
        );
        assert!(
            res_mode0.compute_units_consumed <= mode0_max_cu,
            "mode 0 CU regression for {len} B msg: {} > {mode0_max_cu}",
            res_mode0.compute_units_consumed
        );
        println!(
            "verify_sweep_mode0 ({len} B) OK - compute units consumed: {}",
            res_mode0.compute_units_consumed
        );

        // Mode 2: runtime-prepared wire pubkey (SHAKE256).
        let ix_mode2 = Instruction {
            program_id,
            accounts: vec![],
            data: build_runtime_prepared_ix_data(&pk, sig, &msg),
        };
        let res_mode2 = mollusk.process_instruction(&ix_mode2, &[]);
        assert!(
            !res_mode2.program_result.is_err(),
            "mode 2 verify failed for {len} B msg: {:?}",
            res_mode2.program_result
        );
        assert!(
            res_mode2.compute_units_consumed <= mode2_max_cu,
            "mode 2 CU regression for {len} B msg: {} > {mode2_max_cu}",
            res_mode2.compute_units_consumed
        );
        println!(
            "verify_sweep_mode2 ({len} B) OK - compute units consumed: {}",
            res_mode2.compute_units_consumed
        );

        // Tampered last byte must be rejected on both modes.
        let mut tampered = msg;
        *tampered.last_mut().unwrap() ^= 0x01;
        for data in [
            build_ix_data(sig, &tampered),
            build_runtime_prepared_ix_data(&pk, sig, &tampered),
        ] {
            let ix_bad = Instruction {
                program_id,
                accounts: vec![],
                data,
            };
            let res_bad = mollusk.process_instruction(&ix_bad, &[]);
            assert!(
                res_bad.program_result.is_err(),
                "expected failure on tampered {len} B msg"
            );
        }
    }
}
