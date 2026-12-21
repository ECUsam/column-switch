import ExposureLabels
import ExposureTag
import ExposureAssembly

/-! Reindex exact-support scalar labels by their support and nonzero
payload. A uniform full tape can then be restricted to those locations,
retaining unused coordinates in the auxiliary factor. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.ExposureSupport
open ExposureLabels ExposureTag ProductAverage
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {R A F : Type} [Fintype R] [Field F] {M b : ℕ}

def pad [Zero A] (s : Finset R) (x : s → A) (i : R) : A :=
  if h : i ∈ s then x ⟨i,h⟩ else 0

theorem mem_support [Zero A] {x : R → A} {i : R} :
    i ∈ support x ↔ x i ≠ 0 := by
  simp only [support,mem_filter,mem_univ,true_and]

def slot (x : Scalar R F b M) : Slots R M :=
  ⟨support x.val,mem_powersetCard.mpr ⟨subset_univ _,x.property⟩⟩

def payload (s : Slots R M) (x : s.val → Active (Fin b → F)) : R → Fin b → F :=
  pad s.val fun i => (x i).val

theorem present (s : Slots R M) (x : s.val → Active (Fin b → F)) :
    support (payload s x) = s.val := by
  ext i
  by_cases h : i ∈ s.val
  · simp [support,payload,pad,h,(x ⟨i,h⟩).property]
  · simp [support,payload,pad,h]

def label (s : Slots R M) (x : s.val → Active (Fin b → F)) : Scalar R F b M :=
  ⟨payload s x,by rw [present]; exact (mem_powersetCard.mp s.property).2⟩

def bundle (s : Slots R M) : (s.val → Active (Fin b → F)) ≃
    {x : Scalar R F b M // slot x = s} where
  toFun x := ⟨label s x,Subtype.ext (present s x)⟩
  invFun x i := ⟨x.val.val i.val,by
    have hi : i.val ∈ (slot x.val).val := by rw [x.property]; exact i.property
    exact mem_support.mp hi⟩
  left_inv x := by
    funext i
    apply Subtype.ext
    exact dite_eq_left i.property
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    by_cases h : i ∈ s.val
    · exact dite_eq_left h
    · have he : x.val.val i = 0 := by
        by_contra ne
        have hi : i ∈ (slot x.val).val := mem_support.mpr ne
        rw [x.property] at hi
        exact h hi
      exact (dite_eq_right h).trans he.symm

theorem decompose [Fintype F] (f : Scalar R F b M → ℚ) :
    ∑ x, f x = ∑ s : Slots R M, ∑ x : s.val → Active (Fin b → F), f (label s x) := by
  rw [← Fintype.sum_fiberwise slot f]
  refine sum_congr rfl fun s _ => ?_
  exact (Equiv.sum_comp (bundle s) (fun z => f z.val)).symm

theorem restrict [Fintype A] [Nonempty A] (s : Finset R) (P : (s → A) → Prop) :
    prob (fun a : R → A => P (fun i => a i.val)) = prob P :=
  ExposureAssembly.split (Equiv.piEquivPiSubtypeProd (fun i => i ∈ s) (fun _ => A)) P

end CST2.ExposureSupport
#print axioms CST2.ExposureSupport.mem_support
#print axioms CST2.ExposureSupport.present
#print axioms CST2.ExposureSupport.decompose
#print axioms CST2.ExposureSupport.restrict
