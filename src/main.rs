// The benchmark always measures fresh, seed-only parameter generation.
fn compiled_parameters(_: &str) -> Option<&'static [u8]> {
    None
}
mod engine;
mod field;
mod merkle;
mod pow;
mod protocol;
use engine::Public;
use field::{E, F};
use protocol::{commit, elapsed, prove, verify, Stats};
use std::time::Instant;
fn main() {
    let args: Vec<String> = std::env::args().collect();
    let flag = |i: usize, d: &str| args.get(i).cloned().unwrap_or_else(|| d.to_owned());
    let name = flag(1, "wide");
    let audit_name = name.clone();
    let wire = match name.as_str() {
        "reuse" => 4,
        "curve" => 3,
        "fold" => 2,
        "short" => 1,
        _ => 0,
    };
    let anchored = matches!(
        name.as_str(),
        "anchor" | "anchor4" | "short" | "fold" | "curve" | "reuse"
    );
    let name = match name.as_str() {
        "anchor" | "short" | "fold" | "curve" | "reuse" => "tailone".to_string(),
        "anchor4" => "tailone4".to_string(),
        _ => name,
    };
    let ood: usize = flag(2, "4").parse().unwrap();
    let tags: usize = flag(3, "1").parse().unwrap();
    assert!((3..=4).contains(&ood) && (1..=2).contains(&tags));
    let seed: u64 = flag(4, "1592").parse().unwrap();
    let tests: usize = flag(5, "5").parse().unwrap();
    assert!(tests > 0);
    let (mut lg, mut plan) = match name.as_str() {
        "tiny" => (10, vec![(2, 3, 7), (3, 4, 9)]),
        "wide" => (
            20,
            vec![(5, 8, 104), (4, 96, 45), (3, 384, 34), (3, 1536, 27)],
        ),
        // Single-step 2^-128 query budgets, for comparison only.
        "step128" => (
            20,
            vec![(5, 8, 99), (4, 96, 42), (3, 384, 32), (3, 1536, 26)],
        ),
        "step129" => (
            20,
            vec![(5, 8, 99), (4, 96, 43), (3, 384, 32), (3, 1536, 26)],
        ),
        "tailtwo4" => (20, vec![(5, 4, 127), (4, 8, 65), (3, 32, 33), (3, 128, 22)]),
        "tailone" => (20, vec![(5, 8, 99), (3, 8, 65), (3, 32, 33), (3, 128, 22)]),
        "tailone4" => (20, vec![(5, 4, 127), (3, 8, 65), (3, 32, 33), (3, 128, 22)]),
        "tailtwo" => (20, vec![(5, 8, 99), (4, 8, 65), (3, 32, 33), (3, 128, 22)]),
        "tail888" => (20, vec![(5, 8, 99), (3, 8, 65), (3, 32, 33), (3, 128, 22)]),
        "tail48" => (20, vec![(5, 8, 99), (4, 96, 43), (2, 32, 33), (3, 128, 22)]),
        "tail4" => (
            20,
            vec![(5, 8, 99), (4, 96, 43), (3, 384, 32), (2, 128, 22)],
        ),
        "tail16" => (20, vec![(5, 8, 99), (4, 32, 33), (4, 128, 22)]),
        "tailquarter" => (20, vec![(5, 4, 127), (4, 32, 28), (4, 128, 19)]),
        "multi" => (
            20,
            vec![(5, 8, 108), (4, 96, 46), (3, 384, 35), (3, 1536, 28)],
        ),
        "light" => (
            20,
            vec![(5, 8, 104), (4, 40, 56), (3, 96, 45), (3, 256, 36)],
        ),
        "half" => (
            20,
            vec![(4, 2, 412), (4, 64, 49), (4, 448, 33), (3, 1536, 27)],
        ),
        _ => panic!("expected wide | light | half | multi | step128 | step129 | tiny"),
    };
    let t = Instant::now();
    use engine::Kind::*;
    let kind = match flag(6, "r32").as_str() {
        "r32" => R32,
        "r32p" => R32p,
        "r16" => R16,
        "r16p" => R16p,
        "v16" => V16,
        "pair8" => Pair8,
        "pair8p" => Pair8p,
        _ => panic!("unknown kind"),
    };
    let compact = match flag(7, "full").as_str() {
        "full" => false,
        "compact" => true,
        _ => panic!("bad transcript"),
    };
    let samples = match (kind, name.as_str()) {
        (R16 | R16p, "light") => Some([111, 58, 46, 37]),
        (R16 | R16p, "wide") => Some([111, 46, 35, 28]),
        (R16 | R16p, "step128") => Some([105, 44, 33, 26]),
        (V16 | Pair8 | Pair8p, "step128") => Some([98, 42, 32, 26]),
        (R32 | R32p, _) | (_, "tiny" | "light" | "wide") => None,
        _ => panic!("plan not audited for this seed"),
    };
    if let Some(c) = samples {
        for (p, n) in plan.iter_mut().zip(c) {
            p.2 = n;
        }
    }
    let switch_ood: usize = flag(8, "1").parse().unwrap();
    let cap: u32 = flag(9, "0").parse().unwrap();
    if matches!(
        name.as_str(),
        "tailquarter" | "tailtwo4" | "tailone" | "tailone4"
    ) {
        assert_eq!(cap, 20);
    }
    if name.starts_with("tail") {
        assert!(kind == R32p && ood == 4 && tags == 1 && compact && switch_ood == 1);
    }
    let gate_plan = match (name.as_str(), cap) {
        ("tailtwo4" | "tailone4", 20) => Some((
            [127, 55, 28, 19],
            [
                29917520907893,
                35386813354191,
                144499556866534,
                652776016549347,
            ],
        )),
        ("tailone", 20) => Some((
            [85, 55, 28, 19],
            [
                51550923815223,
                35386813354191,
                144499556866534,
                652776016549347,
            ],
        )),
        ("tailquarter", 20) => Some((
            [127, 28, 19, 0],
            [29917520907893, 141564593323461, 605816890163232, 0],
        )),
        (_, 0) => None,
        ("tailtwo" | "tail888", 20) => Some((
            [85, 55, 28, 19],
            [
                65060720027052,
                35386813354191,
                144499556866534,
                652776016549347,
            ],
        )),
        ("tail48", 20) => Some((
            [85, 36, 28, 19],
            [
                65060720027052,
                35559826369502,
                144499556866534,
                652776016549347,
            ],
        )),
        ("tail4", 20) => Some((
            [85, 36, 28, 19],
            [
                65060720027052,
                35559826369502,
                280899255968808,
                652776016549347,
            ],
        )),
        ("tail16", 20) => Some((
            [85, 28, 19, 0],
            [65060720027052, 141564593323461, 605816890163232, 0],
        )),
        ("step128", 16) => Some((
            [86, 37, 29, 23],
            [
                321412597939670u64,
                591484462170486,
                9213720540126038,
                2950208235883805,
            ],
        )),
        ("step128", 20) => Some((
            [83, 36, 27, 23],
            [
                21326559200368,
                71119652739005,
                34255170497172,
                2950208235883805,
            ],
        )),
        ("step129", 16) => Some((
            [87, 38, 29, 24],
            [
                396960170711963,
                2459614575685597,
                4606860270063019,
                47763055075810544,
            ],
        )),
        ("step129", 20) => Some((
            [85, 36, 28, 22],
            [
                65060720027052,
                35559826369502,
                280899255968808,
                45556804423742,
            ],
        )),
        _ => panic!("gates require step128 or step129 with cap 16 or 20"),
    };
    if let Some((ns, _)) = gate_plan {
        assert!(kind == R32p && ood == 4 && tags == 1 && compact && switch_ood == 1);
        for (st, k) in plan.iter_mut().zip(ns) {
            st.2 = k;
        }
    }
    if anchored && name == "tailone" {
        plan[0].2 = 82;
    }
    let profile = std::env::var("COL_PROFILE").unwrap_or_else(|_| "base".into());
    let head: usize = std::env::var("COL_HEAD_D")
        .unwrap_or_else(|_| "0".into())
        .parse()
        .unwrap();
    let mut override_gates: Option<Vec<u64>> = None;
    if profile != "base" || head != 0 {
        assert_eq!(audit_name, "reuse");
        assert_eq!(flag(10, "direct"), "sc");
        let new = [61912810871891u64, 252768709128434, 1142167875243927];
        let prior = [35386813354191u64, 144499556866534, 652776016549347];
        let (samples, h0, tail) = match (profile.as_str(), head) {
            ("p81", 0) => (81, 26599859998988, prior),
            ("old79", 0) => (79, 46209263997720, prior),
            ("p79", 0) => (79, 80854648116131, new),
            ("p78", 0) => (78, 30694920175042, new),
            ("m14", 14) => (72, 18190271529851, prior),
            ("m32", 32) => (55, 35176549886893, prior),
            ("m74", 74) => {
                plan[0].1 = 4;
                (90, 26369424403495, prior)
            }
            ("scale22", 0) => {
                lg = 22;
                (79, 80854648116131, new)
            }
            ("three", 0) => {
                plan = vec![(5, 8, 79), (4, 32, 28), (4, 128, 19)];
                (79, 80854648116131, new)
            }
            _ => panic!("invalid profile"),
        };
        plan[0].2 = samples;
        override_gates = Some(if plan.len() == 3 {
            vec![h0, tail[1], tail[2]]
        } else {
            vec![h0, tail[0], tail[1], tail[2]]
        });
    }
    let gen_start = Instant::now();
    let eaa = match (std::env::var("CS_BASE"), std::env::var("CS_DEG")) {
        (Err(std::env::VarError::NotPresent), Err(std::env::VarError::NotPresent)) => None,
        (Ok(k), Ok(d)) => {
            assert_eq!(
                (audit_name.as_str(), flag(10, "direct").as_str()),
                ("reuse", "sc")
            );
            Some((k.parse::<usize>().unwrap(), d.parse::<usize>().unwrap()))
        }
        _ => panic!("set both CS_BASE and CS_DEG or neither"),
    };
    let sc = match flag(10, "direct").as_str() {
        "direct" => false,
        "sc" => true,
        _ => panic!("direct|sc"),
    };
    let mode = std::env::var("CS_SETUP").unwrap_or_else(|_| "legacy".into());
    let short_last = match std::env::var("CS_CODEC").as_deref().unwrap_or("full") {
        "full" => false,
        "delta" => true,
        _ => panic!("unknown codec"),
    };
    let schedule = match mode.as_str() {
        "legacy" => 0,
        "indexed" => 55,
        "indexed56" => 56,
        "indexed78" => 78,
        _ => panic!("invalid setup"),
    };
    let gen_ms;
    let pp = if schedule == 0 {
        assert!(!short_last);
        let mut pp = Public::configured(
            lg, &plan, ood, tags, seed, kind, compact, switch_ood, head, eaa,
        );
        gen_ms = elapsed(gen_start);
        if let Some(hs) = override_gates {
            pp = pp.gated(&hs);
        } else if let Some((_, mut hs)) = gate_plan {
            if anchored {
                hs[0] = if name == "tailone" {
                    44541799380097
                } else {
                    29917520907893
                };
            }
            pp = pp.gated(&hs[..plan.len()]);
        }
        if sc {
            pp = pp.terminal_sc();
        }
        if anchored {
            pp = pp.anchored().wire(wire);
        } else if name == "tailone" {
            pp = pp.single(140600049336384);
        }
        if !anchored && name == "tailone4" {
            pp = pp.single(42432006637206);
        }
        pp
    } else {
        assert_eq!(
            (
                profile.as_str(),
                eaa,
                ood,
                tags,
                kind,
                compact,
                switch_ood,
                head,
                wire
            ),
            (
                "p79",
                Some((512, 6)),
                4,
                1,
                engine::Kind::R32p,
                true,
                1,
                0,
                4
            )
        );
        let pp = Public::indexed(seed, schedule, short_last, false);
        for (x, st) in plan.iter_mut().zip(&pp.stages) {
            x.2 = st.count;
        }
        gen_ms = elapsed(gen_start);
        pp
    };
    let setup = elapsed(t);
    if let Some((k, d)) = eaa {
        println!(
            "cs_base={k} cs_deg={d} cs_layers={} cs_dist=nonzero",
            (32768 / k).ilog2()
        );
    }
    let config_id: String = pp.id.iter().map(|b| format!("{b:02x}")).collect();
    println!("profile={profile} lg={lg} head_mix={head} gen_ms={gen_ms:.6} config_id={config_id} by_stage={:?}",pp.stages.iter().map(|s|s.pp_bytes()).collect::<Vec<_>>());
    let name = audit_name;
    assert!(!pp.one_row() || sc);
    println!(
        "threads={} b3={} one_gate={}",
        engine::workers::count(),
        merkle::b3(),
        pp.one_gate
    );
    assert!(!pp.two || sc);
    println!("sc={sc}");
    let params = pp.stages.iter().map(|s| s.pp_bytes()).sum::<usize>();
    println!(
        "basis={kind:?} compact={compact} params_bytes={params} s={:?}",
        plan.iter().map(|x| x.2).collect::<Vec<_>>()
    );
    let input: Vec<F> = (0u64..(1 << lg)).map(F).collect();
    let point = vec![E::from(F(7)); lg];
    let mut s = Stats::default();
    let t = Instant::now();
    let (cm, st) = commit(&pp, &input, &mut s);
    let ct = elapsed(t);
    let tag_ms = s.ood;
    let t = Instant::now();
    let answer = protocol::evaluation(&st, &point);
    let eval_ms = elapsed(t);
    let t = Instant::now();
    let (ans, pr) = prove(&pp, &st, &cm, &point, answer, &mut s);
    let ot = elapsed(t);
    println!("curve_ms={:.4}", s.curve);
    println!("full_probe={}", engine::full_probe());
    println!("first_core_ms={:.4}", s.first_core);
    let groups = pp.stages.len();
    let last = pp.stages.last().unwrap().d;
    let fixed_bytes = groups * 32
        + 24 * (tags
            + if pp.wire == 4 {
                62 + pp.stages[1..].iter().map(|st| 2 * st.c + 2).sum::<usize>()
            } else if pp.wire == 3 {
                62 + 4 * pp.stages[1..].iter().map(|st| st.c).sum::<usize>()
            } else if pp.wire == 2 {
                62 + pp.stages[1..]
                    .iter()
                    .map(|st| 5 * (st.c + 1) + 2 * st.c)
                    .sum::<usize>()
            } else if pp.wire == 1 {
                62 + 9 * 10
            } else if pp.mle_anchor {
                62 + 9 * 11
            } else if pp.one_gate != 0 {
                64 + 9 * 11
            } else if pp.two {
                60 + 10 * 11
            } else {
                (lg - last.ilog2() as usize) * (2 * ood + 3)
            }
            + if pp.wire >= 2 {
                0
            } else {
                (groups - 1) * switch_ood
            }
            + last)
        + 8 * s.gates.len()
        + if sc { 48 * last.ilog2() as usize } else { 0 };
    for (i, g) in s.gates.iter().enumerate() {
        let ch: String = g.challenge.iter().map(|c| format!("{c:02x}")).collect();
        println!(
            "pow_gate={i} challenge={ch} threshold={} nonce={} trials={} ns={} offset={}",
            g.threshold,
            g.nonce,
            g.nonce as u128 + 1,
            g.ns,
            g.offset
        );
    }
    println!(
        "pow_max={cap} pow_gates={} pow_trials={} pow_ns={}",
        s.gates.len(),
        s.gates.iter().map(|g| g.nonce as u128 + 1).sum::<u128>(),
        s.gates.iter().map(|g| g.ns).sum::<u128>()
    );
    assert_eq!(cm.len() + pr.len(), fixed_bytes + s.merkle_bytes);
    println!(
        "wire={wire} switch_ood={} fixed_bytes={fixed_bytes}",
        if pp.wire >= 2 { 0 } else { switch_ood }
    );
    assert_eq!(ans, E::from(F(7 * ((1 << lg) - 1))));
    drop(st);
    let t = Instant::now();
    let valid = verify(&pp, &cm, &point, ans, &pr);
    let first = elapsed(t);
    assert!(valid);
    let mut vt = Vec::new();
    for _ in 0..tests {
        let t = Instant::now();
        assert!(std::hint::black_box(verify(&pp, &cm, &point, ans, &pr)));
        vt.push(elapsed(t));
    }
    let avg = vt.iter().sum::<f64>() / tests as f64;
    println!("verify_reps={tests} avg_verify_ms={avg:.6} public_eval_ms={eval_ms:.4}");
    vt.sort_by(f64::total_cmp);
    assert!(!verify(&pp, &cm, &point, ans + E::ONE, &pr));
    let mut prof = [0.; 5];
    for _ in 0..tests {
        assert!(protocol::profiled(&pp, &cm, &point, ans, &pr, &mut prof))
    }
    for v in &mut prof {
        *v /= tests as f64;
    }
    println!("v_parts_ms={:.6?} enc_parts_ms={:.3?}", prof, s.stages);
    use sha2::{Digest, Sha256};
    if wire == 1 {
        let mut full = pr.clone();
        assert_eq!(s.recovered.len(), 9);
        for &(pos, b) in s.recovered.iter().rev() {
            let mut v = Vec::new();
            b.put(&mut v);
            full.splice(pos..pos, v);
        }
        println!(
            "restored_hash={:x}",
            Sha256::new()
                .chain_update(&cm)
                .chain_update(full)
                .finalize()
        );
    }
    println!(
        "sha_ni={} ssse3={} sse41={} proof_hash={:x}",
        has_sha(),
        has_ssse3(),
        has_sse41(),
        Sha256::new().chain_update(&cm).chain_update(&pr).finalize()
    );
    let t = Instant::now();
    for _ in 0..tests {
        assert!(std::hint::black_box(protocol::verify_plain(
            &pp, &cm, &point, ans, &pr
        )));
    }
    println!("plain_ms={:.6}", elapsed(t) / tests as f64);
    let mut bad = pr.clone();
    *bad.last_mut().unwrap() ^= 1;
    assert!(!verify(&pp, &cm, &point, ans, &bad));
    println!(
        "setup_mode={mode} short_last={short_last} last_distinct={}",
        s.last_distinct
    );
    if schedule != 0 {
        let t = Instant::now();
        let lean = Public::indexed(seed, schedule, short_last, true);
        let setup_ms = elapsed(t);
        assert_eq!(pp.id, lean.id);
        let lean_params = lean.stages.iter().map(|s| s.pp_bytes()).sum::<usize>();
        let t = Instant::now();
        assert!(verify(&lean, &cm, &point, ans, &pr));
        let lean_first = elapsed(t);
        let mut times = Vec::new();
        for _ in 0..tests {
            let t = Instant::now();
            assert!(std::hint::black_box(verify(&lean, &cm, &point, ans, &pr)));
            times.push(elapsed(t));
        }
        times.sort_by(f64::total_cmp);
        assert!(!verify(&lean, &cm, &point, ans, &bad));
        println!("lean_setup_ms={setup_ms:.6} lean_params_bytes={lean_params} lean_first_ms={lean_first:.6} lean_verify_ms={:.6}",times[tests/2]);
    } else {
        println!("lean_setup_ms=0 lean_params_bytes=0 lean_first_ms=0 lean_verify_ms=0");
    }
    let directions = if wire >= 3 {
        0
    } else if wire == 2 {
        5
    } else {
        ood
    };
    println!("case={name} ood={directions} tags={tags} seed={seed} setup_ms={setup:.4} commit_ms={ct:.4} open_ms={ot:.4} total_ms={:.4} verify_ms={:.4} first_verify_ms={first:.4} cm_bytes={} proof_bytes={} all_bytes={} auth_bytes={} result={} tamper=rejected",ct+ot,vt[tests/2],cm.len(),pr.len(),pr.len()+cm.len(),s.merkle_bytes,ans.0.0);
    println!("encode_ms={:.3?} merkle_ms={:.3?} tag_ms={:.3} ood_open_ms={:.3} sumfold_ms={:.3} weights_ms={:.3} switch_ms={:.3} auth_ms={:.3}",s.enc,s.tree,tag_ms,s.ood-tag_ms,s.sum,s.update,s.switch,s.auth);
}
fn has_sha() -> bool {
    #[cfg(target_arch = "x86_64")]
    {
        std::is_x86_feature_detected!("sha")
    }
    #[cfg(not(target_arch = "x86_64"))]
    {
        false
    }
}
fn has_ssse3() -> bool {
    #[cfg(target_arch = "x86_64")]
    {
        std::is_x86_feature_detected!("ssse3")
    }
    #[cfg(not(target_arch = "x86_64"))]
    {
        false
    }
}
fn has_sse41() -> bool {
    #[cfg(target_arch = "x86_64")]
    {
        std::is_x86_feature_detected!("sse4.1")
    }
    #[cfg(not(target_arch = "x86_64"))]
    {
        false
    }
}
