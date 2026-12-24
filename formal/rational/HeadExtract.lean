import Corollary43

/-!
Appendix B.1. The set of parents is a property of the frozen root and
scalar, independently of the opening. The solver uses the right inverse
on the entire measured agreement set. It never selects from a list of
consistent matrices. Only checks on that same set are required.
-/
open Finset
open scoped Classical
noncomputable section
namespace CST2.HeadExtract
open Tensor Lift Coordinates RecordGeometry CST2.Bind Head

set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
variable {F K N C : Type} [Field F] [Field K] [Algebra F K] [Fintype N]
  {a b T L m : ℕ}

/-- The predicate defining the paper's W(R,v), with Y the registered table. -/
def W (D : N → Word Bool b → F) (Y : N → Word Bool a → F)
    (T : ℕ) (z : Word K a × Word K b) (v : K) (X : MatrixMap F a b) : Prop :=
  T ≤ (supp D Y X).card ∧ Anchor.key z (embed K X) = v

/-- Recover the head by a fixed interpolation map, rejecting a short
support or any discrepancy in the reconstructed support or projection. -/
def run (D : N → Word Bool b → F) (Y : N → Word Bool a → F)
    (T : ℕ) (π : Word Bool a → K) (x : (Word Bool b → F) →ₗ[F] K) :
    Option (MatrixMap F a b) :=
  let p := observer F K (Word Bool a) π
  let S := supp D (p ∘ Y) x
  let X := rep F D Y S
  if T ≤ S.card ∧ supp D Y X = S ∧ x = p.comp X then some X else none

variable [Fintype F] {D : N → Word Bool b → F} {Y : N → Word Bool a → F}
  {z : Word K a × Word K b} {v : K} {X X' : MatrixMap F a b}
  {val : Word Bool a → K} {q₀ : Claim F K a b} {q : C → Claim F K a b}
  {w : Draw K C a} {x : (Word Bool b → F) →ₗ[F] K}

/-- Separating the frozen parents proves uniqueness even for a competitor
that need not satisfy any of the row declarations of the opening. -/
theorem unique (hz : Valid K D Y T m z)
    (hX : W D Y T z v X) (hX' : W D Y T z v X') : X = X' := by
  have mem : ∀ U : MatrixMap F a b, W D Y T z v U →
      embed K U ∈ (parentsAt F D Y T).image (embed K) := by
    intro U hU
    exact mem_image.mpr ⟨U, mem_filter.mpr ⟨mem_maps U, hU.1⟩, rfl⟩
  apply embed_injective K
  exact hz.1 (mem X hX) (mem X' hX') (hX.2.trans hX'.2.symm)

/-- A known support of sufficient size gives the same linear solution
for every choice of right inverse used by rep. -/
theorem interpolate (hL : ListBound F D T L) (hq : L < Fintype.card F)
    {S : Finset N} (ht : T ≤ S.card) (hs : S ⊆ supp D Y X) :
    rep F D Y S = X := by
  obtain ⟨R, hr, he⟩ := rep_spec Y hL hq ht
  have hc : S ⊆ supp D ((LinearMap.id : (Word Bool a → F) →ₗ[F] (Word Bool a → F)) ∘ Y) X := hs
  rw [he]
  exact (interp_unique hr hc).symm

theorem run_witness (hL : ListBound F D T L) (hq : L < Fintype.card F)
    (ht : T ≤ (supp D (observer F K (Word Bool a) w.1 ∘ Y) x).card)
    (hw : Witness D Y q₀ q (obs w) x X) : run D Y T w.1 x = some X := by
  obtain ⟨hs, hp, _⟩ := hw
  unfold obs at hs hp
  rw [chart_res] at hs hp
  have hr := interpolate hL hq ht hs.symm.subset
  unfold run
  dsimp only
  rw [hr, ite_eq_left ⟨ht, hs, hp⟩]

variable [Fintype K] [Fintype C]

/-- A passing projected candidate supplies a member of W, unique among
all close parents, with exact support and all response equations. -/
theorem extract (hz : Valid K D Y T m z)
    (star : C) (ha : q star = query F (chi b z.2) val)
    (hv : ∑ i, chi a z.1 i * val i = v)
    (ok : w ∉ sampleFailures D Y T q₀ q)
    (ht : T ≤ (supp D (observer F K (Word Bool a) w.1 ∘ Y) x).card)
    (hp : Passed q₀ q (obs w) w.2 x) :
    ∃ X, W D Y T z v X ∧ (∀ X', W D Y T z v X' → X' = X) ∧
      Witness D Y q₀ q (obs w) x X := by
  obtain ⟨U, hw⟩ := lift_all ok x ht hp
  have hW : W D Y T z v U := by
    constructor
    · rw [hw.1]
      unfold obs
      rw [chart_res]
      exact ht
    · have he := hw.2.2.2 star
      rw [ha, query_value] at he
      rw [key_eval z U val, he]
      exact hv
  exact ⟨U, hW, fun _ h => unique hz h hW, hw⟩

/-- The same program handles every candidate chosen after the draw.
The value reconstruction is specialized in HeadValue. -/
theorem solved (hL : ListBound F D T L) (hq : L < Fintype.card F)
    (hz : Valid K D Y T m z) (star : C) (ha : q star = query F (chi b z.2) val)
    (hv : ∑ i, chi a z.1 i * val i = v)
    (ok : w ∉ sampleFailures D Y T q₀ q)
    (value : MatrixMap F a b → K) (claimed : K)
    (hread : ∀ X, Matches q₀ q X → value X = claimed)
    (x : (Word Bool b → F) →ₗ[F] K)
    (ht : T ≤ (supp D (observer F K (Word Bool a) w.1 ∘ Y) x).card)
    (hp : Passed q₀ q (obs w) w.2 x) :
    ∃ X, run D Y T w.1 x = some X ∧ W D Y T z v X ∧
      (∀ X', W D Y T z v X' → X' = X) ∧ value X = claimed := by
  obtain ⟨U, hW, hu, hw⟩ := extract hz star ha hv ok ht hp
  exact ⟨U, run_witness hL hq ht hw, hW, hu, hread U hw.2.2⟩

end CST2.HeadExtract
#print axioms CST2.HeadExtract.unique
#print axioms CST2.HeadExtract.interpolate
#print axioms CST2.HeadExtract.run_witness
#print axioms CST2.HeadExtract.extract
#print axioms CST2.HeadExtract.solved
