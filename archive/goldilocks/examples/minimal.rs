//! Two openings of one fixed commitment with an independently predictable MLE.
use column_switch::{Pcs, DIM, LEN, MODULUS};
use sha2::{Digest, Sha256};

fn main() {
    let pcs = Pcs::new(2310);
    let values = (0..LEN as u64).collect::<Vec<_>>();
    assert!(pcs.commit(&values[1..]).is_none());
    let state = pcs.commit(&values).unwrap();
    let cm = state.commitment();
    let mut other = [[0; 3]; DIM];
    other[0] = [0, 1, 0];
    other[DIM - 1] = [0, 0, 1];
    let verifier = Pcs::new(2310);
    for (z, expected) in [
        ([[7, 0, 0]; DIM], [7 * (LEN as u64 - 1), 0, 0]),
        (other, [0, 1 << (DIM - 1), 1]),
    ] {
        let (y, proof) = state.open(&z).unwrap();
        assert_eq!(y, expected);
        assert!(verifier.verify(&cm, &z, y, &proof));
        let mut wrong = y;
        wrong[0] += 1;
        assert!(!verifier.verify(&cm, &z, wrong, &proof));
        assert!(!verifier.verify(&cm[..55], &z, y, &proof));
        assert!(!verifier.verify(&cm, &z, [MODULUS, 0, 0], &proof));
        assert!(!verifier.verify(&cm, &z, y, &proof[1..]));
        println!(
            "value={y:?} cm_bytes={} proof_bytes={} cm_proof_sha256={:x}",
            cm.len(),
            proof.len(),
            Sha256::new()
                .chain_update(cm)
                .chain_update(&proof)
                .finalize()
        );
    }
}
