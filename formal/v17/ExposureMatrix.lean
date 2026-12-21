import ExposureMap
import ExposurePair
import ExposureSizes

/-! Transfer both E.2 events to the generator rows. An independent
pair has total block rank at least two. Its three scalar differences
are nonzero, so the unconditional scalar cap supplies all three line
bounds before the pair event is used. -/
open Finset Module
open scoped Classical
noncomputable section
namespace CST2.ExposureMatrix
open Tensor ExposureSeed
set_option maxHeartbeats 2600000
set_option maxRecDepth 6400

variable {k len b m n Z D T L : ℕ} {F : Type} [Field F]
  (w : Seed F b m n) (hk : k = b * 2^n) (hl : len = m * 2^n)

def zip (u v : Message F b n) : Message (F × F) b n :=
  fun i j => (u i j,v i j)

theorem zip_encode (u v : Message F b n) (a : Fin m × Word Bool n) :
    encode (zip u v) w a = (encode u w a,encode v w a) :=
  Prod.ext (map_seed (LinearMap.fst F F F) (zip u v) w a)
    (map_seed (LinearMap.snd F F F) (zip u v) w a)

variable [DecidableEq F]

theorem symbol (u v : F) :
    TripleScore.score 0 u v = (TensorPlane.score (u,v) : ℤ) := by
  by_cases h : u = 0
  · subst u
    by_cases k : v = 0
    · subst v; simp [TripleScore.score,TensorPlane.score]
    · simp [TripleScore.score,TensorPlane.score,k,Ne.symm k]
  by_cases k : v = 0
  · subst v; simp [TripleScore.score,TensorPlane.score,h,Ne.symm h]
  by_cases e : u = v
  · subst v; simp [TripleScore.score,TensorPlane.score,h,Ne.symm h]
  simp [TripleScore.score,TensorPlane.score,h,Ne.symm h,k,e]

variable (hz : ∀ x : Message F b n, x ≠ 0 → ExposureScalar.zeros (encode x w) ≤ Z)
    (hd : ∀ x : Message (F × F) b n,
      2 ≤ ∑ i, finrank F (space (F := F) x i) →
      ExposurePair.Limits (encode x w) Z → ∑ a, TensorPlane.score (encode x w a) ≤ D)

include hz in
theorem limits (u v : Message F b n) (hu : u ≠ 0) (hv : ∀ a : F, v ≠ a • u) :
    ExposurePair.Limits (encode (zip u v) w) Z := by
  have hv0 : v ≠ 0 := by simpa only [zero_smul] using hv 0
  have hvu : v ≠ u := by simpa only [one_smul] using hv 1
  constructor
  · simp only [zip_encode]
    exact hz u hu
  · simp only [zip_encode]
    exact hz v hv0
  · have h := hz (u-v) (sub_ne_zero.mpr hvu.symm)
    have eq (a : Fin m × Word Bool n) :
        encode (u-v) w a = encode u w a - encode v w a := congrFun (map_sub (linear w) u v) a
    simp only [ExposureScalar.zeros,eq,sub_eq_zero] at h
    simp only [zip_encode]
    exact h

include hz hd in
theorem score : DenseRows.scoreCap (A w hk hl) D := by
  intro u v hu hv
  have hu' := nonzero hk hu
  have hv' (a : F) : input F hk v ≠ a • input F hk u :=
    fun h => hv a ((input F hk).injective (h.trans (map_smul _ _ _).symm))
  have h := hd (zip (input F hk u) (input F hk v))
    (ExposureSizes.pair_lower _ hu' hv') (limits w hz _ _ hu' hv')
  refine le_trans (le_of_eq ?_) ((Nat.cast_le (α:=ℤ)).mpr h)
  rw [Nat.cast_sum]
  apply Fintype.sum_equiv (addresses hl)
  intro i
  rw [eval,eval,zip_encode,← TripleScore.distinct_symbols]
  exact symbol _ _

include hz hd in
theorem scalar [Fintype F] (cert : DenseList.gap L len Z D T = true) :
    CodeProject.scalarList (A w hk hl) T L :=
  DenseRows.scalar _ (zero w hk hl hz) (score w hk hl hz hd) cert

end CST2.ExposureMatrix
#print axioms CST2.ExposureMatrix.zip_encode
#print axioms CST2.ExposureMatrix.symbol
#print axioms CST2.ExposureMatrix.limits
#print axioms CST2.ExposureMatrix.score
#print axioms CST2.ExposureMatrix.scalar
