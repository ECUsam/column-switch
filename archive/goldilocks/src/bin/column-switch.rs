//! File interface for the four fixed, SHA-256 Simple 4/2/2 profiles.
use column_switch::{Pcs, Point, Profile, DIM, LEN, MODULUS};
use std::env;
use std::ffi::OsString;
use std::fs::{self, File};
use std::io::{Read, Write};
use std::path::Path;
use std::process::ExitCode;

const HELP: &str = "\
column-switch [--profile low512|p79|p78|base] [--seed U64] COMMAND
Defaults: low512, public seed 2600, SHA-256.

  info                              Print configuration ID and parameter bytes
  sample TABLE POINT                Write the benchmark table and point
  commit TABLE CM                   Commit to a table
  open TABLE CM POINT VALUE PROOF   Recommit, compare CM, write value and proof
  verify CM POINT VALUE PROOF       Check a statement without the table

Files are binary. Outputs must be new files. See docs/cli.md for the formats.";
// A conservative bound. Charge each sample a full leaf and unshared path,
// and count all fixed bytes including the separately supplied commitment.
const PROOF_LIMIT: usize = 4072 + (82 + 55 + 28 + 19) * (256 + 18 * 32);
type Result<T> = std::result::Result<T, String>;

fn read(path: &Path, limit: usize, exact: bool) -> Result<Vec<u8>> {
    let mut data = Vec::new();
    File::open(path)
        .and_then(|file| file.take(limit as u64 + 1).read_to_end(&mut data))
        .map_err(|err| format!("{}: {err}", path.display()))?;
    if data.len() > limit || (exact && data.len() != limit) {
        let bound = if exact { "exactly" } else { "at most" };
        return Err(format!(
            "{}: expected {bound} {limit} bytes",
            path.display()
        ));
    }
    Ok(data)
}

fn coefficients(path: &Path, count: usize) -> Result<Vec<u64>> {
    let raw = read(path, count * 8, true)?;
    raw.chunks_exact(8)
        .enumerate()
        .map(|(i, chunk)| {
            let x = u64::from_le_bytes(chunk.try_into().unwrap());
            if x >= MODULUS {
                return Err(format!("{}: noncanonical coefficient {i}", path.display()));
            }
            Ok(x)
        })
        .collect()
}

fn point(path: &Path) -> Result<Point> {
    let words = coefficients(path, 3 * DIM)?;
    Ok(std::array::from_fn(|i| {
        words[3 * i..3 * i + 3].try_into().unwrap()
    }))
}

// Reserve all output files before writing. Never truncate an input or an
// existing output, including when two arguments alias the same path.
fn write_new(outputs: &[(&Path, &[u8])]) -> Result<()> {
    let mut files = Vec::new();
    let result = (|| {
        for &(path, _) in outputs {
            let file = File::create_new(path).map_err(|e| format!("{}: {e}", path.display()))?;
            files.push(file);
        }
        for (file, &(path, bytes)) in files.iter_mut().zip(outputs) {
            file.write_all(bytes)
                .map_err(|e| format!("{}: {e}", path.display()))?;
        }
        Ok(())
    })();
    if result.is_err() {
        let created = files.len();
        drop(files);
        for &(path, _) in &outputs[..created] {
            let _ = fs::remove_file(path);
        }
    }
    result
}

fn check_env() -> Result<()> {
    for (name, range) in [("COL_THREADS", 1..=64), ("COL_SPLIT", 0..=4)] {
        if let Some(raw) = env::var_os(name) {
            let parsed = raw.to_str().and_then(|s| s.parse::<usize>().ok());
            if !parsed.is_some_and(|n| range.contains(&n)) {
                return Err(format!("{name} must be an integer in {range:?}"));
            }
        }
    }
    if env::var_os("COL_HASH").is_some_and(|s| s != "sha256") {
        return Err("this CLI requires SHA-256, unset COL_HASH or set it to sha256".into());
    }
    Ok(())
}

fn run() -> Result<ExitCode> {
    let mut args = env::args_os().skip(1);
    let mut profile = Profile::Low512;
    let mut seed = 2600;
    let command = loop {
        match args.next().as_deref().and_then(|s| s.to_str()) {
            Some("--profile") => {
                profile = match args.next().as_deref().and_then(|s| s.to_str()) {
                    Some("low512") => Profile::Low512,
                    Some("p79") => Profile::Main79,
                    Some("p78") => Profile::Short78,
                    Some("base") => Profile::Original82,
                    _ => return Err("expected --profile low512|p79|p78|base".into()),
                };
            }
            Some("--seed") => {
                seed = args
                    .next()
                    .and_then(|s| s.to_str()?.parse().ok())
                    .ok_or("expected --seed followed by an unsigned 64-bit integer")?;
            }
            Some("--help" | "-h") => {
                println!("{HELP}");
                return Ok(ExitCode::SUCCESS);
            }
            Some(cmd) => break cmd.to_owned(),
            None => return Err(HELP.into()),
        }
    };
    let files: Vec<OsString> = args.collect();
    let paths: Vec<_> = files.iter().map(Path::new).collect();
    check_env()?;
    let setup = || Pcs::with_profile(seed, profile);
    match (command.as_str(), paths.as_slice()) {
        ("info", []) => {
            let pcs = setup();
            let id: String = pcs
                .configuration_id()
                .iter()
                .map(|v| format!("{v:02x}"))
                .collect();
            println!(
                "profile={profile:?} seed={seed} hash=sha256 config_id={id} params_bytes={}",
                pcs.parameter_bytes()
            );
        }
        ("sample", [table, z]) => {
            let values: Vec<_> = (0..LEN as u64).flat_map(u64::to_le_bytes).collect();
            let coords: Vec<_> = [7u64, 0, 0]
                .into_iter()
                .flat_map(u64::to_le_bytes)
                .collect();
            write_new(&[(table, &values), (z, &coords.repeat(DIM))])?;
        }
        ("commit", [table, cm]) => {
            let values = coefficients(table, LEN)?;
            let pcs = setup();
            let state = pcs.commit(&values).ok_or("invalid table")?;
            write_new(&[(cm, &state.commitment())])?;
        }
        ("open", [table, cm, z, value, proof]) => {
            let expected = read(cm, 56, true)?;
            let z = point(z)?;
            let values = coefficients(table, LEN)?;
            let pcs = setup();
            let state = pcs.commit(&values).ok_or("invalid table")?;
            if state.commitment() != expected.as_slice() {
                return Err("commitment mismatch, check the table, seed and profile".into());
            }
            let (y, pr) = state.open(&z).ok_or("invalid point")?;
            let bytes: Vec<_> = y.into_iter().flat_map(u64::to_le_bytes).collect();
            write_new(&[(value, &bytes), (proof, &pr)])?;
            println!("value={y:?} proof_bytes={}", pr.len());
        }
        ("verify", [cm, z, value, proof]) => {
            let expected = read(cm, 56, true)?;
            let z = point(z)?;
            let y = coefficients(value, 3)?.try_into().unwrap();
            let pr = read(proof, PROOF_LIMIT, false)?;
            if !setup().verify(&expected, &z, y, &pr) {
                eprintln!("REJECT");
                return Ok(ExitCode::FAILURE);
            }
            println!("ACCEPT");
        }
        _ => return Err(format!("unexpected command or file count\n{HELP}")),
    }
    Ok(ExitCode::SUCCESS)
}

fn main() -> ExitCode {
    run().unwrap_or_else(|e| {
        eprintln!("column-switch: {e}");
        ExitCode::from(2)
    })
}
