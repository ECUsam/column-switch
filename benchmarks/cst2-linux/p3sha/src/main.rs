//! Timing-only public fixtures. SplitMix64 does not supply protocol challenges.
use std::time::Instant;
mod affinity;

mod baby {
    use p3_baby_bear::BabyBear as F;
    include!("field_run.rs");
}

mod koala {
    use p3_koala_bear::KoalaBear as F;
    include!("field_run.rs");
}

#[derive(Clone, Copy)]
struct Rng(u64);
impl Rng {
    fn word(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }
    fn sample(&mut self, p: u32) -> u32 {
        let modulus = p as u64;
        loop {
            let z = self.word();
            if z >= modulus.wrapping_neg() % modulus {
                return (z % modulus) as u32;
            }
        }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    assert!(
        args.len() == 4,
        "baby|koala low2|low4|low8|capacity|caplow|johnson|johnson8|johnson16 <seed> random|linear"
    );
    let seed = args[2].parse::<u64>().unwrap();
    let random = match args[3].as_str() {
        "random" => true,
        "linear" => false,
        _ => panic!("bad input fixture"),
    };
    let t = Instant::now();
    rayon::ThreadPoolBuilder::new()
        .num_threads(8)
        .build_global()
        .unwrap();
    assert_eq!(rayon::current_num_threads(), 8);
    let pool = t.elapsed().as_nanos();
    println!(
        "threads=8 pool_ns={pool} seed={seed} fixture={} field={} profile={}",
        args[3], args[0], args[1]
    );
    match args[0].as_str() {
        "baby" => baby::run(&args[1], seed, random),
        "koala" => koala::run(&args[1], seed, random),
        _ => panic!("unknown field"),
    }
}
