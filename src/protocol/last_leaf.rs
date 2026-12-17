//! Seven differences per distinct final leaf. The root authenticates all eight
//! values, and the transcript absorbs the same full opening as the long wire.
use super::{eqrow, evaluate_row, Code, Public, E};

const LANES: usize = 8;
const FIELD_BYTES: usize = 24;
const WIDTH: usize = LANES * FIELD_BYTES;
const LENGTH: usize = 8192;

/// The public constructor selects the 512-by-six EAA head. Also check the
/// schedule at the protocol boundary so no other wire parses this format.
pub(super) fn supported(pp: &Public) -> bool {
    let [head, first, second, last] = pp.stages.as_slice() else {
        return false;
    };
    pp.wire == 4
        && pp.lg == 20
        && pp.late
        && pp.compact
        && pp.mle_anchor
        && !pp.two
        && head.uses_eaa()
        && (head.c, head.b, head.d) == (5, 8, 32768)
        && (first.c, first.b, first.d) == (3, 8, 4096)
        && matches!((head.count, first.count), (79, 55 | 56) | (78, 55))
        && (second.c, second.b, second.d, second.count) == (3, 32, 512, 28)
        && (last.c, last.b, last.d, last.count) == (3, 128, 64, 19)
        && !last.uses_eaa()
}

// Tree::open emits the unique leaves in increasing index order. The original
// draws, including repetitions, still govern verification and batching.
fn distinct(st: &Code, indices: &[usize]) -> Option<Vec<usize>> {
    if st.c != 3
        || st.d != 64
        || st.n() != LENGTH
        || indices.is_empty()
        || indices.iter().any(|&j| j >= LENGTH)
    {
        return None;
    }
    let mut ids = indices.to_vec();
    ids.sort_unstable();
    ids.dedup();
    Some(ids)
}

pub(super) fn write(
    proof: &mut Vec<u8>,
    st: &Code,
    indices: &[usize],
    mut auth: &[u8],
) -> Option<()> {
    for _ in distinct(st, indices)? {
        let first = E::take(&mut auth)?;
        for _ in 1..LANES {
            (E::take(&mut auth)? - first).put(proof);
        }
    }
    proof.extend_from_slice(auth);
    Some(())
}

/// Return the full opening prefix and the number of bytes restored.
/// merkle::verify determines exactly how many sibling digests are consumed.
pub(super) fn expand(
    st: &Code,
    indices: &[usize],
    alphas: &[E],
    end: &[E],
    mut proof: &[u8],
) -> Option<(Vec<u8>, usize)> {
    if alphas.len() != 3 || end.len() != 64 {
        return None;
    }
    let ids = distinct(st, indices)?;
    let saved = ids.len() * FIELD_BYTES;
    let payload = ids.len() * (WIDTH - FIELD_BYTES);
    let remaining = proof.len().checked_sub(payload)?;
    // Each queried path has at most one sibling per level. Never copy an
    // unbounded attacker-supplied suffix into the temporary frame.
    let cap = remaining.min(ids.len() * LENGTH.ilog2() as usize * 32);
    let mut frame = Vec::with_capacity(ids.len() * WIDTH + cap);
    let weights = eqrow(E::ONE, alphas);
    for j in ids {
        let mut delta = [E::ZERO; LANES - 1];
        // Sum chi_i = 1, including at Boolean challenges. Thus
        // v_0 = (D_3 end)_j - sum_{i>0} chi_i (v_i - v_0).
        let mut first = evaluate_row(st, j, &[], end);
        for (d, &weight) in delta.iter_mut().zip(&weights[1..]) {
            *d = E::take(&mut proof)?;
            first = first - weight * *d;
        }
        first.put(&mut frame);
        for d in delta {
            (first + d).put(&mut frame);
        }
    }
    frame.extend_from_slice(proof.get(..cap)?);
    Some((frame, saved))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        engine::{Kind, Tape},
        field::P,
        merkle::{self, Tree},
        protocol::fold,
    };

    #[test]
    fn final_differences_reconstruct_the_exact_authenticated_frame() {
        let plan = [(5, 8, 79), (3, 8, 55), (3, 32, 28), (3, 128, 19)];
        let mut pp =
            Public::configured(20, &plan, 4, 1, 15, Kind::R32p, true, 1, 0, Some((512, 6)))
                .terminal_sc()
                .anchored()
                .wire(4);
        assert!(supported(&pp));
        pp.stages[1].count = 56;
        assert!(supported(&pp));
        pp.stages[0].count = 78;
        assert!(!supported(&pp));
        pp.stages[1].count = 55;
        assert!(supported(&pp));
        pp.stages[0].count = 79;
        pp.stages[1].count = 54;
        assert!(!supported(&pp));
        pp.stages[1].count = 55;

        let st = &pp.stages[3];
        let mut rng = Tape::new(b"short last leaf test");
        let x = rng.vector(8 * 64);
        let tree = Tree::new(st.encode(&x), WIDTH);
        // Repeated, unsorted, neighboring and boundary queries.
        let indices = [8191, 3, 0, 2, 8191, 0, 1];
        let full = tree.open(&indices);
        let mut compact = Vec::new();
        write(&mut compact, st, &indices, &full).unwrap();
        assert_eq!(full.len() - compact.len(), 5 * FIELD_BYTES);
        let physical_len = compact.len();
        compact.extend_from_slice(&[0x55; 288]);

        for alphas in [rng.vector(3), vec![E::ONE; 3], vec![E::ZERO; 3]] {
            let mut end = x.clone();
            for &t in &alphas {
                fold(&mut end, t);
            }
            let (frame, saved) = expand(st, &indices, &alphas, &end, &compact).unwrap();
            let mut cursor = frame.as_slice();
            let leaves = merkle::verify(tree.root(), LENGTH, WIDTH, &indices, &mut cursor).unwrap();
            let used = frame.len() - cursor.len();
            assert_eq!(&frame[..used], full);
            assert_eq!(used - saved, physical_len);
            assert_eq!(leaves[0], leaves[4]);
            assert_eq!(leaves[2], leaves[5]);

            let valid = |wire: &[u8]| {
                let (frame, _) = expand(st, &indices, &alphas, &end, wire)?;
                merkle::verify(tree.root(), LENGTH, WIDTH, &indices, &mut frame.as_slice())?;
                Some(())
            };
            let mut bad = compact.clone();
            // An encoding of the modulus must never reduce silently to zero.
            bad[16..24].copy_from_slice(&P.to_le_bytes());
            assert!(expand(st, &indices, &alphas, &end, &bad).is_none());
            for pos in [0, 5 * 7 * FIELD_BYTES - 1, physical_len - 1] {
                let mut bad = compact.clone();
                bad[pos] ^= 1;
                assert!(valid(&bad).is_none());
                assert!(valid(&compact[..pos]).is_none());
            }
            assert!(expand(st, &[LENGTH], &alphas, &end, &compact).is_none());
            assert!(expand(st, &indices, &alphas, &end[..63], &compact).is_none());
        }
    }
}
