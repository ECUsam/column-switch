import ExposureSwift

/-! The comparison is invariant under the enumeration chosen on the
label type and on the ideal sample space, including when rows and
addresses already have a computational equality decision. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.ExposureSwiftAPI
open ExposureLabels ExposureTag ProductAverage
set_option maxHeartbeats 240000

variable {F J R Ω Z : Type} [Field F] [Fintype R] [Fintype J] [Fintype F]
  [Fintype Ω] [Fintype Z] [Nonempty Z] {b M : ℕ}

abbrev ideal (J R F : Type) [Fintype J] [Fintype R] [Fintype F] :
    Fintype (J → R → F) := inferInstance

abbrev labels (R F : Type) [Fintype R] [Field F] [Fintype F] (b M : ℕ) :
    Fintype (Scalar R F b M) := inferInstance

theorem row_major [d : DecidableEq F] [u : Fintype (J → R → F)]
    [v : Fintype (Scalar R F b M)]
    (E : (Fin b → F) →ₗ[F] (J → F)) (hb : b ≤ Fintype.card J) (rank : Full E b)
    (pos : 0 < b) (small : 2*((Fintype.card J + b)*M) < Fintype.card F)
    (e : Ω ≃ (J → R → Fˣ) × Z) (bad : (J → R → F) → Prop) :
    (∑ x : Scalar R F b M, prob (fun w =>
      bad (fun j i => ((e w).1 j i : F) * E (x.val i) j))) ≤
      2 * ∑ x : Scalar R F b M, prob (fun a : J → R → F =>
        bad (fun j i => if x.val i = 0 then 0 else a j i)) := by
  have hd : d = (fun _ _ => Classical.propDecidable _) := Subsingleton.elim _ _
  have hu : u = ideal J R F := Subsingleton.elim _ _
  have hv : v = labels R F b M := Subsingleton.elim _ _
  subst d u v
  exact ExposureSwift.row_major E hb rank pos small e bad

end CST2.ExposureSwiftAPI
#print axioms CST2.ExposureSwiftAPI.row_major
