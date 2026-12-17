//! Column Switch, Simple 4/2/2, on a table of 2^20 Goldilocks elements.
//!
//! Use [`Pcs::with_profile`] and [`Profile::Low512`] for the CLI default.
//! [`Pcs::new`] retains the original 82-query setup for reproducibility.
//! Parameters are generated from a public benchmark seed. Commitments do
//! not hide the input. This implementation is intended for research.
//!
//! Set `COL_HASH` (default `sha256`, experimental `blake3`) before any
//! setup. The tree hash is process-wide and bound into the configuration.
//! Indexed profiles require SHA-256. Use [Verifier] to check their proofs
//! without expanding the entire parameter set.
#![allow(dead_code)] // the comparison binary exercises the other wire formats
#[cfg(feature = "embed-params")]
include!(concat!(env!("OUT_DIR"), "/fixed.rs"));
#[cfg(not(feature = "embed-params"))]
fn compiled_parameters(_: &str) -> Option<&'static [u8]> {
    None
}
mod engine;
mod field;
mod merkle;
mod pow;
mod protocol;
use engine::{Kind, Public};
use field::{E, F};
use protocol::Stats;

/// Number of multilinear variables.
pub const DIM: usize = 20;
/// Number of table entries, ordered by increasing binary index.
pub const LEN: usize = 1 << DIM;
/// All input coefficients must be strictly less than this prime.
pub const MODULUS: u64 = field::P;
/// Coefficients in the basis 1,u,u^2 with u^3=2.
pub type Scalar = [u64; 3];
/// Coordinate 0 folds the high bit of the evaluation vector.
pub type Point = [Scalar; DIM];
/// The 32-byte Merkle root followed by the 24-byte anchor evaluation.
pub type Commitment = [u8; 56];

/// Reusable public parameters for both proving and verification.
pub struct Pcs(Public);

/// Verification-only parameters. Indexed profiles derive the needed rows
/// on demand. Other profiles use their original setup for compatibility.
pub struct Verifier(Public);

#[cfg(all(test, feature = "embed-params"))]
#[test]
fn compiled_setup_matches_sequential_tape() {
    let seed = EMBEDDED_SEED;
    let pcs = Pcs::with_profile(seed, Profile::Low512);
    let descriptor = format!(
        "Column-v2/Goldilocks-cubic-2/CST2/20/[(5, 8, 79), (3, 8, 55), (3, 32, 28), (3, 128, 19)]/4/1/{seed}/R32p/NoAuxBytes/EAA-FqStar-v1/512/6"
    );
    let mut tape = engine::Tape::new(b"column-benchmark/setup-v1");
    tape.absorb(1, &seed.to_le_bytes());
    tape.absorb(2, descriptor.as_bytes());
    assert!(compiled_parameters(&descriptor).is_some());
    assert!(compiled_parameters(&(descriptor + "/other")).is_none());
    pcs.0.check_compiled(tape);
}
/// Fix one profile before generating any public parameters. A transcript ID
/// separates schedules. Indexed and Delta share their transcript and differ
/// only in the encoding of the last opening. Select the codec out of band.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Profile {
    /// Original paired head with 82 samples.
    Original82,
    /// Paired head with 79 samples and updated work thresholds.
    Main79,
    /// Paired head with 78 samples and a stricter first gate.
    Short78,
    /// Main79 sampling with a 512-dimensional, degree-six EAA base.
    Low512,
    /// Indexed Low512 parameters with all eight final leaf values.
    Indexed,
    /// Indexed parameters with seven differences per distinct final leaf.
    Delta,
    /// Delta with 56 samples at the first tail.
    Delta56,
    /// Delta with 78 head samples and 55 first-tail samples.
    Delta78,
}
/// A commitment with its private opening state. The same instance may be
/// opened at several points without recomputing the first Merkle tree.
pub struct Committed<'a> {
    pcs: &'a Pcs,
    cm: Commitment,
    state: protocol::State,
}
fn scalar([a, b, c]: Scalar) -> Option<E> {
    (a < MODULUS && b < MODULUS && c < MODULUS).then_some(E(F(a), F(b), F(c)))
}
fn point(z: &Point) -> Option<Vec<E>> {
    z.iter().copied().map(scalar).collect()
}
impl Profile {
    fn parameters(self, seed: u64, lean: bool) -> Public {
        let (samples, gates) = match self {
            Self::Indexed | Self::Delta | Self::Delta56 | Self::Delta78 => {
                assert!(!merkle::b3(), "indexed profiles require SHA-256");
                let schedule = match self {
                    Self::Delta78 => 78,
                    Self::Delta56 => 56,
                    _ => 55,
                };
                return Public::indexed(seed, schedule, self != Self::Indexed, lean);
            }
            Profile::Original82 => (
                82,
                [
                    44541799380097,
                    35386813354191,
                    144499556866534,
                    652776016549347,
                ],
            ),
            Profile::Main79 | Profile::Low512 => (
                79,
                [
                    80854648116131,
                    61912810871891,
                    252768709128434,
                    1142167875243927,
                ],
            ),
            Profile::Short78 => (
                78,
                [
                    30694920175042,
                    61912810871891,
                    252768709128434,
                    1142167875243927,
                ],
            ),
        };
        let plan = [(5, 8, samples), (3, 8, 55), (3, 32, 28), (3, 128, 19)];
        let eaa = (self == Profile::Low512).then_some((512, 6));
        Public::configured(DIM, &plan, 4, 1, seed, Kind::R32p, true, 1, 0, eaa)
            .gated(&gates)
            .terminal_sc()
            .anchored()
            .wire(4)
    }
}

fn verify(pp: &Public, cm: &[u8], z: &Point, y: Scalar, proof: &[u8]) -> bool {
    if cm.len() != 56 {
        return false;
    }
    let (Some(z), Some(y)) = (point(z), scalar(y)) else {
        return false;
    };
    protocol::verify(pp, cm, &z, y, proof)
}

impl Verifier {
    /// Construct a verifier for a fixed seed and profile.
    /// Indexed profiles require SHA-256.
    pub fn new(seed: u64, profile: Profile) -> Self {
        Self(profile.parameters(seed, true))
    }
    /// Identifier used by the prover and verifier transcripts.
    pub fn configuration_id(&self) -> [u8; 32] {
        self.0.id
    }
    /// Bytes in retained code arrays, excluding metadata and scratch space.
    pub fn parameter_bytes(&self) -> usize {
        self.0.stages.iter().map(|s| s.pp_bytes()).sum()
    }
    /// Check a complete proof without the input table or prover state.
    pub fn verify(&self, cm: &[u8], z: &Point, y: Scalar, proof: &[u8]) -> bool {
        verify(&self.0, cm, z, y, proof)
    }
}

impl Pcs {
    /// Reproduce the original 82-query wire=4 benchmark setup.
    pub fn new(seed: u64) -> Self {
        Self::with_profile(seed, Profile::Original82)
    }
    /// Fix the profile explicitly, independent of benchmark profile overrides.
    /// The prover and verifier must agree on the public seed, profile and hash.
    /// Indexed profiles require SHA-256.
    pub fn with_profile(seed: u64, profile: Profile) -> Self {
        Self(profile.parameters(seed, false))
    }
    /// Transcript identifier of this exact parameter configuration.
    pub fn configuration_id(&self) -> [u8; 32] {
        self.0.id
    }
    /// Size of the expanded code arrays, excluding metadata and scratch space.
    pub fn parameter_bytes(&self) -> usize {
        self.0.stages.iter().map(|s| s.pp_bytes()).sum()
    }
    /// Commit to a table of LEN canonical base field elements.
    pub fn commit(&self, values: &[u64]) -> Option<Committed<'_>> {
        if values.len() != LEN || values.iter().any(|&a| a >= MODULUS) {
            return None;
        }
        let msg = values.iter().copied().map(F).collect::<Vec<_>>();
        let (cm, state) = protocol::commit(&self.0, &msg, &mut Stats::default());
        Some(Committed {
            pcs: self,
            cm: cm.try_into().ok()?,
            state,
        })
    }
    /// Verify a complete proof against a supplied commitment, point and claim.
    /// Noncanonical field elements and trailing proof data are rejected.
    pub fn verify(&self, cm: &[u8], z: &Point, y: Scalar, proof: &[u8]) -> bool {
        verify(&self.0, cm, z, y, proof)
    }
}
impl Committed<'_> {
    /// Return only the public commitment, without the table and opening state.
    pub fn commitment(&self) -> Commitment {
        self.cm
    }
    /// Evaluate the multilinear extension at `z` and produce its proof.
    /// Returns `None` if a point coefficient is noncanonical.
    pub fn open(&self, z: &Point) -> Option<(Scalar, Vec<u8>)> {
        let z = point(z)?;
        let y = protocol::evaluation(&self.state, &z);
        let (_, proof) = protocol::prove(
            &self.pcs.0,
            &self.state,
            &self.cm,
            &z,
            y,
            &mut Stats::default(),
        );
        Some(([y.0 .0, y.1 .0, y.2 .0], proof))
    }
}
