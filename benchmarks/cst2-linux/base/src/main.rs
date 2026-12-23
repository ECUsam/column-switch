//! One fresh process per sample. SplitMix64 is used for workloads only.
use column_switch31::{
    evaluate,
    field::{E, F, NAME, P},
    Profile, Public, Timings, N,
};
use sha2::{Digest, Sha256};
use std::time::Instant;
mod affinity;
fn main() {
    let args: Vec<_> = std::env::args().collect();
    let profile = Profile::parse(args.get(1).map(String::as_str).unwrap_or("wide"))
        .expect("swift|dense8|dense16|denselong|lift|liftshort|diagonal|d16|dlong|wide|short|wide8|widers|shortrs|hybrid");
    let seed = args.get(2).map(|x| x.parse().unwrap()).unwrap_or(2600u64);
    let reps = args.get(3).map(|x| x.parse().unwrap()).unwrap_or(21u32);
    let random = args.get(4).map(String::as_str).unwrap_or("random") == "random";
    assert!(reps > 0);
    let mut state = seed;
    let mut next = || loop {
        state = state.wrapping_add(0x9e3779b97f4a7c15);
        let mut x = state;
        x = (x ^ (x >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        x = (x ^ (x >> 27)).wrapping_mul(0x94d049bb133111eb);
        x ^= x >> 31;
        let p = P as u64;
        if x >= p.wrapping_neg() % p {
            break (x % p) as u32;
        }
    };
    let input: Vec<_> = (0..N)
        .map(|i| if random { next() } else { i as u32 })
        .collect();
    let point: Vec<_> = (0..20)
        .map(|_| {
            if random {
                E::from_u32(next())
            } else {
                E::from_u32(7)
            }
        })
        .collect();
    // Digest the full workload and the base-field evaluation point outside the timer.
    {
        let mut fixture = Vec::with_capacity((N + 20) * 4);
        for &x in &input {
            fixture.extend_from_slice(&x.to_le_bytes());
        }
        for &x in &point {
            let E(F(y, _), _, _) = x;
            assert_eq!(x, E::from_u32(y));
            fixture.extend_from_slice(&y.to_le_bytes());
        }
        println!("fixture_sha256={:x}", Sha256::digest(&fixture));
    }
    let mut id = [0u8; 32];
    id[..8].copy_from_slice(&seed.to_le_bytes());
    let mut tm = Timings::default();
    let value = evaluate(&input, &point).unwrap();
    let E(F(a, b), F(c, d), F(e, f)) = value;
    assert_eq!(value, E::from_u32(a));
    println!("public_value={a} edge={},{},{}", input[0],input[N/2],input[N-1]);
    println!("field={NAME} seed={seed} profile={profile:?} workers={} random={random} value={a},{b},{c},{d},{e},{f}",rayon::current_num_threads());
    let start = Instant::now();
    let pp = Public::new(id, profile);
    let setup = start.elapsed().as_nanos();
    let start = Instant::now();
    let mut cm = pp.commit(&input, &mut tm).unwrap();
    let commit = start.elapsed().as_nanos();
    let head = tm.encode_ns;
    let hash = tm.tree_ns;
    let start = Instant::now();
    let proof = pp.open(&mut cm, &point, value, &mut tm).expect("claim");
    let open = start.elapsed().as_nanos();
    let verify = affinity::serial(|| {
        let start = Instant::now();
        for _ in 0..reps {
            assert!(
                pp.verify(cm.bytes(), &point, value, std::hint::black_box(&proof)),
                "honest opening"
            )
        }
        start.elapsed().as_nanos() / reps as u128
    });
    let start = Instant::now();
    let lean = column_switch31::Verifier::new(id, profile);
    let lsetup = start.elapsed().as_nanos();
    let start = Instant::now();
    assert!(lean.verify(cm.bytes(), &point, value, &proof));
    let first = start.elapsed().as_nanos();
    println!(
        "lean_setup_ns={lsetup} lean_verify_ns={first} lean_bytes={}",
        lean.pp_bytes()
    );
    if std::env::var_os("ROW_TRACE").is_some() {
        let mut elapsed = [0u128; 4];
        let mut terms = [[0u128; 5]; 4];
        for i in 0..reps as usize {
            for j in 0..4 {
                let mode = (i + j + seed as usize) % 4;
                let t = Instant::now();
                assert!(pp.timed_verify(
                    cm.bytes(),
                    &point,
                    value,
                    std::hint::black_box(&proof),
                    mode as u8,
                    &mut terms[mode]
                ));
                elapsed[mode] += t.elapsed().as_nanos();
            }
        }
        for (m, v) in elapsed.iter().enumerate() {
            let [a, b, c, d, e] = terms[m].map(|t| t / (reps as u128));
            let all = v / (reps as u128);
            println!("mode={m} total={all} reconstruction={a} row0={b} row1={c} row2={d} row3={e}");
        }
    }
    let start = Instant::now();
    for _ in 0..reps {
        assert!(pp.verify_parallel(cm.bytes(), &point, value, std::hint::black_box(&proof)));
    }
    println!(
        "parallel_verify_ns={}",
        start.elapsed().as_nanos() / reps as u128
    );
    let mut corrupt = proof.clone();
    let j = corrupt.len() / 2;
    corrupt[j] ^= 1;
    assert!(!pp.verify(cm.bytes(), &point, value, &corrupt));
    assert!(proof.len() + column_switch31::CM_BYTES <= pp.max_bytes());
    let mut trials = 0u128;
    let mut time = 0;
    for (i, r) in tm.gates.iter().enumerate() {
        print!("pow_gate={i} challenge=");
        for x in r.challenge {
            print!("{x:02x}")
        }
        println!(
            " threshold={} nonce={} trials={} ns={}",
            r.threshold,
            r.nonce,
            r.nonce + 1,
            r.ns
        );
        trials += r.nonce as u128 + 1;
        time += r.ns;
    }
    println!(
        "pow_gates={} pow_trials={trials} pow_ns={time}",
        tm.gates.len()
    );
    println!("setup_ns={setup} public_bytes={} bench_commit_ns={commit} prove_ns={open} bench_verify_ns={verify} verify_reps={reps} total_bytes={} max_bytes={} tamper=rejected",pp.pp_bytes(),proof.len()+column_switch31::CM_BYTES,pp.max_bytes());
    println!("head_ns={head} head_tree_ns={hash} tails_ns={} tail_trees_ns={} direction_ns={} projection_ns={} transpose_ns={}",tm.encode_ns-head,tm.tree_ns-hash,tm.direction_ns,tm.project_ns,tm.transpose_ns);
    println!(
        "proof_hash={:x}",
        Sha256::new()
            .chain_update(cm.bytes())
            .chain_update(&proof)
            .finalize()
    );
}
