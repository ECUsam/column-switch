//! Run a file-only prover and verifier in separate processes.
use column_switch::{LEN, MODULUS};
use sha2::{Digest, Sha256};
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

struct Trial(PathBuf);
impl Trial {
    fn new() -> Self {
        let nonce = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let path = std::env::temp_dir().join(format!("cs-{}-{nonce}", std::process::id()));
        fs::create_dir(&path).unwrap();
        Self(path)
    }
    fn run(&self, args: &[&str], status: i32) -> String {
        let result = Command::new(env!("CARGO_BIN_EXE_column-switch"))
            .current_dir(&self.0)
            .env("COL_HASH", "sha256")
            .env("COL_THREADS", "2")
            .args(args)
            .output()
            .unwrap();
        assert_eq!(
            result.status.code(),
            Some(status),
            "args {args:?}: {result:?}"
        );
        String::from_utf8(result.stdout).unwrap()
    }
}
impl Drop for Trial {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn default_cli_matches_low512_seed_2600() {
    let t = Trial::new();
    let info = t.run(&["info"], 0);
    assert!(
        info.contains("config_id=3bc061b7345bb69eecdc94a4924cd1dc358dcf0ff57700303978c67aadb9cbf3")
    );
    assert!(info.contains("params_bytes=25422592"));
    let sample = ["sample", "table", "point"];
    let open = ["open", "table", "cm", "point", "value", "proof"];
    let verify = ["verify", "cm", "point", "value", "proof"];
    t.run(&sample, 0);
    assert_eq!(
        fs::metadata(t.0.join("table")).unwrap().len(),
        LEN as u64 * 8
    );
    t.run(&["commit", "table", "cm"], 0);
    t.run(&open, 0);
    let cm = fs::read(t.0.join("cm")).unwrap();
    let mut proof = fs::read(t.0.join("proof")).unwrap();
    assert_eq!(cm.len(), 56);
    assert_eq!(proof.len(), 98192);
    let hash = Sha256::new()
        .chain_update(&cm)
        .chain_update(&proof)
        .finalize();
    assert_eq!(
        format!("{hash:x}"),
        "3610fe732cfedaf62735fca3538e8ecbab72653dfb4fe0bd5afde11aa1c30cea"
    );
    let mut y = [0; 24];
    y[..8].copy_from_slice(&7340025u64.to_le_bytes());
    assert_eq!(fs::read(t.0.join("value")).unwrap(), y);
    // No witness or proving state in the verifier's directory.
    fs::remove_file(t.0.join("table")).unwrap();
    assert_eq!(t.run(&verify, 0).trim(), "ACCEPT");
    t.run(&[&["--profile", "p79"][..], &verify].concat(), 1);
    t.run(&[&["--seed", "2601"][..], &verify].concat(), 1);
    proof[0] ^= 1;
    fs::write(t.0.join("proof"), &proof).unwrap();
    t.run(&verify, 1);
    y[..8].copy_from_slice(&MODULUS.to_le_bytes());
    fs::write(t.0.join("value"), y).unwrap();
    t.run(&verify, 2);
    fs::write(t.0.join("value"), [0u8; 23]).unwrap();
    t.run(&verify, 2);
}

#[test]
fn input_errors_never_overwrite_a_file() {
    let t = Trial::new();
    t.run(&["--seed", "wrong", "info"], 2);
    t.run(&["--profile", "wrong", "info"], 2);
    t.run(&["sample", "table", "point"], 0);
    t.run(&["sample", "new_table", "point"], 2);
    assert!(!t.0.join("new_table").exists());
    fs::write(t.0.join("cm"), [0; 56]).unwrap();
    t.run(&["open", "table", "cm", "point", "value", "proof"], 2);
    assert!(!t.0.join("value").exists() && !t.0.join("proof").exists());
    assert_eq!(fs::read(t.0.join("cm")).unwrap(), [0; 56]);
}
