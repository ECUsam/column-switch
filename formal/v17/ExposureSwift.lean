import ExposureSupport
import ExposureFiber

/-! Swift change of measure with the exact scalar label type. The
sum compares all messages of support size M simultaneously. Setup
randomness for other tables can be carried in the Z factor. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.ExposureSwift
open ExposureLabels ExposureTag ExposureSupport ProductAverage
set_option maxHeartbeats 130000
set_option maxRecDepth 6500
abbrev enumeration (I A : Type) [Fintype I] [Fintype A] : Fintype (I → A) := inferInstance

theorem reindex {D I J F : Type} [AddCommGroup D] [Fintype D] [Fintype I]
    [Fintype J] [Field F] [Fintype F] [Module F D] {b : ℕ}
    [d : Fintype (I → Active D)] [u : Fintype (I → J → Fˣ)] [v : Fintype (I → J → F)]
    (E : D →ₗ[F] (J → F)) (hb : b ≤ Fintype.card J) (rank : Full E b) (pos : 0 < b)
    (size : Fintype.card D = Fintype.card F ^ b)
    (small : 2*((Fintype.card J + b)*Fintype.card I) < Fintype.card F)
    (bad : (I → J → F) → Prop) :
    (∑ x : I → Active D, prob (fun a : I → J → Fˣ => bad (ExposureDiagonal.run E x a))) ≤
      2 * ∑ _x : I → Active D, prob bad := by
  have hu : u = enumeration I (J → Fˣ) := Subsingleton.elim _ _
  have hv : v = enumeration I (J → F) := Subsingleton.elim _ _
  subst u v
  exact ExposureFiber.transfer_any E hb rank pos size small bad

variable {F J R Ω Z : Type} [Field F] [Fintype R] {b M : ℕ}
  (E : (Fin b → F) →ₗ[F] (J → F))

def actual (x : Scalar R F b M) (a : R → J → Fˣ) (i : R) (j : J) : F :=
  (a i j : F) * E (x.val i) j

def ideal (x : Scalar R F b M) (a : R → J → F) (i : R) (j : J) : F :=
  if x.val i = 0 then 0 else a i j

theorem actual_on (s : Slots R M) (x : s.val → Active (Fin b → F))
    (a : R → J → Fˣ) :
    actual E (label s x) a = pad s.val (ExposureDiagonal.run E x (fun i => a i.val)) := by
  funext i j
  by_cases h : i ∈ s.val
  · simp only [actual,label,payload,pad,dite_eq_left h,ExposureDiagonal.run,output]
  · simp only [actual,label,payload,pad,dite_eq_right h,map_zero,Pi.zero_apply,mul_zero]

theorem ideal_on (s : Slots R M) (x : s.val → Active (Fin b → F))
    (a : R → J → F) :
    ideal (label s x) a = pad s.val (fun i => a i.val) := by
  funext i j
  by_cases h : i ∈ s.val
  · simp only [ideal,label,payload,pad,dite_eq_left h,ite_eq_right (x ⟨i,h⟩).property]
  · simp only [ideal,label,payload,pad,dite_eq_right h,ite_true,Pi.zero_apply]

variable [Fintype F] [Fintype J] [Fintype Ω] [Fintype Z] [Nonempty Z]
    (hb : b ≤ Fintype.card J) (rank : Full E b) (pos : 0 < b)
    (small : 2*((Fintype.card J + b)*M) < Fintype.card F)

theorem actual_mass
    (e : Ω ≃ (R → J → Fˣ) × Z) (bad : (R → J → F) → Prop) (s : Slots R M)
    (x : s.val → Active (Fin b → F)) :
    prob (fun w => bad (actual E (label s x) (e w).1)) =
      prob (fun z => bad (pad s.val (ExposureDiagonal.run E x z))) := by
  refine (ExposureAssembly.split e (fun z => bad (actual E (label s x) z))).trans ?_
  simp only [actual_on]
  exact ExposureSupport.restrict s.val (fun z => bad (pad s.val (ExposureDiagonal.run E x z)))

theorem ideal_mass
    (bad : (R → J → F) → Prop) (s : Slots R M) (x : s.val → Active (Fin b → F)) :
    prob (fun z => bad (ideal (label s x) z)) = prob (fun y => bad (pad s.val y)) := by
  simp only [ideal_on]
  exact ExposureSupport.restrict s.val (fun y => bad (pad s.val y))

include hb rank pos small in
theorem fixed_support (bad : (R → J → F) → Prop) (s : Slots R M) :
    (∑ x : s.val → Active (Fin b → F),
      prob (fun z => bad (pad s.val (ExposureDiagonal.run E x z)))) ≤
        2 * ∑ _x : s.val → Active (Fin b → F), prob (fun y => bad (pad s.val y)) := by
  have hm : 2*((Fintype.card J + b)*Fintype.card ↥s.val) < Fintype.card F := by
    rw [Fintype.card_coe,(mem_powersetCard.mp s.property).2]
    exact small
  have size : Fintype.card (Fin b → F) = Fintype.card F ^ b := by
    rw [Fintype.card_fun,Fintype.card_fin]
  exact reindex (I:=↥s.val) (D:=Fin b → F) E hb rank pos size hm (fun y => bad (pad s.val y))

include hb rank pos small in
theorem transfer
    (e : Ω ≃ (R → J → Fˣ) × Z) (bad : (R → J → F) → Prop) :
    (∑ x : Scalar R F b M, prob (fun w => bad (actual E x (e w).1))) ≤
      2 * ∑ x : Scalar R F b M, prob (fun a => bad (ideal x a)) := by
  rw [decompose,decompose,mul_sum]
  apply sum_le_sum
  intro s _
  simp only [actual_mass,ideal_mass]
  exact fixed_support E hb rank pos small bad s

include hb rank pos small in
theorem row_major
    (e : Ω ≃ (J → R → Fˣ) × Z) (bad : (J → R → F) → Prop) :
    (∑ x : Scalar R F b M, prob (fun w =>
      bad (fun j i => ((e w).1 j i : F) * E (x.val i) j))) ≤
      2 * ∑ x : Scalar R F b M, prob (fun a : J → R → F =>
        bad (fun j i => if x.val i = 0 then 0 else a j i)) := by
  let r := Equiv.piComm (fun _ : J => fun _ : R => Fˣ)
  let t := Equiv.piComm (fun _ : J => fun _ : R => F)
  let e' := e.trans (Equiv.prodCongr r (Equiv.refl Z))
  refine (transfer E hb rank pos small e' (fun y => bad (fun j i => y i j))).trans_eq ?_
  congr 1
  refine sum_congr rfl fun x _ => ?_
  exact (ExposureAssembly.pull t (fun a => bad (fun j i => ideal x a i j))).symm

end CST2.ExposureSwift
#print axioms CST2.ExposureSwift.reindex
#print axioms CST2.ExposureSwift.actual_on
#print axioms CST2.ExposureSwift.ideal_on
#print axioms CST2.ExposureSwift.actual_mass
#print axioms CST2.ExposureSwift.ideal_mass
#print axioms CST2.ExposureSwift.fixed_support
#print axioms CST2.ExposureSwift.transfer
#print axioms CST2.ExposureSwift.row_major
