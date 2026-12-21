//! Column Switch, Simple 4/2/2, on a table of 2^20 Goldilocks elements.
//!
//! Use [`Pcs::with_profile`] and [`Profile::Low512`] for the CLI default.
//! [`Pcs::new`] retains the original 82-query setup for reproducibility.
//! Parameters are generated from a public benchmark seed. Commitments do
//! not hide the input. This implementation is intended for research.
//!
//! Set `COL_HASH` (default `sha256`, experimental `blake3`) before any
//! setup. The tree hash is process-wide and bound into the configuration.
#![allow(dead_code)] // the comparison binary exercises the other wire formats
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
/// Fix one profile before generating any public parameters. A transcript ID
/// separates profiles, but there is no cross-profile setup or tree theorem.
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
impl Pcs {
    /// Reproduce the original 82-query wire=4 benchmark setup.
    pub fn new(seed: u64) -> Self {
        Self::with_profile(seed, Profile::Original82)
    }
    /// Fix the profile explicitly, independent of benchmark profile overrides.
    /// The prover and verifier must agree on the public seed, profile and hash.
    pub fn with_profile(seed: u64, profile: Profile) -> Self {
        let (samples, gates) = match profile {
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
        let eaa = (profile == Profile::Low512).then_some((512, 6));
        Self(
            Public::configured(DIM, &plan, 4, 1, seed, Kind::R32p, true, 1, 0, eaa)
                .gated(&gates)
                .terminal_sc()
                .anchored()
                .wire(4),
        )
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
        if cm.len() != 56 {
            return false;
        }
        let (Some(z), Some(y)) = (point(z), scalar(y)) else {
            return false;
        };
        protocol::verify(&self.0, cm, &z, y, proof)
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
