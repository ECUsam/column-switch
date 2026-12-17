//! Optional offline expansion of one public Low512 seed, using the same sampler
//! as a fresh setup. This feature adds 24.24 MiB of read-only data to the CLI.
#![allow(dead_code)]

#[cfg(not(feature = "embed-params"))]
fn main() {}

#[cfg(feature = "embed-params")]
#[path = "src"]
mod sampler {
    pub mod engine;
    pub mod field;
}
#[cfg(feature = "embed-params")]
use sampler::{engine, field};

#[cfg(feature = "embed-params")]
mod merkle {
    pub type Hash = [u8; 32];
    pub fn b3() -> bool {
        false
    }
}

#[cfg(feature = "embed-params")]
static DESCRIPTOR: std::sync::OnceLock<String> = std::sync::OnceLock::new();

#[cfg(feature = "embed-params")]
fn compiled_parameters(descriptor: &str) -> Option<&'static [u8]> {
    DESCRIPTOR.set(descriptor.to_owned()).unwrap();
    None
}

#[cfg(feature = "embed-params")]
fn main() {
    use std::{env, fs, path::PathBuf};
    println!("cargo:rerun-if-env-changed=CS_EMBED_SEED");
    for path in ["build.rs", "src/engine.rs", "src/engine", "src/field.rs"] {
        println!("cargo:rerun-if-changed={path}");
    }
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    let seed = env::var("CS_EMBED_SEED")
        .unwrap_or_else(|_| "2600".into())
        .parse::<u64>()
        .expect("CS_EMBED_SEED must be an unsigned 64-bit integer");
    let pp = engine::Public::configured(
        20,
        &[(5, 8, 79), (3, 8, 55), (3, 32, 28), (3, 128, 19)],
        4,
        1,
        seed,
        engine::Kind::R32p,
        true,
        1,
        0,
        Some((512, 6)),
    );
    let image = pp.low512_image(env::var("CARGO_CFG_TARGET_ENDIAN").unwrap() == "little");
    fs::write(out.join("fixed.bin"), &image).unwrap();
    let descriptor = DESCRIPTOR.get().unwrap();
    let n = image.len();
    let code = format!(
        r#"
/// Public Low512 seed precomputed in this build.
pub const EMBEDDED_SEED: u64 = {seed};
fn compiled_parameters(descriptor: &str) -> Option<&'static [u8]> {{
    #[repr(align(8))]
    struct Aligned([u8; {n}]);
    static TABLES: Aligned = Aligned(*include_bytes!(concat!(env!("OUT_DIR"), "/fixed.bin")));
    (descriptor == {descriptor:?}).then_some(&TABLES.0[..])
}}
"#
    );
    fs::write(out.join("fixed.rs"), code).unwrap();
}
