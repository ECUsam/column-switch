import Tensor
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel

/-! Appendix E.1. The two additions of G on an arbitrary vector space.
Changes are measured relative to one member of the conditioning cell.
The hypothesis on 2 is needed because either child can come first. -/
open scoped Classical
noncomputable section
namespace CST2.TensorGate
open Tensor
set_option maxHeartbeats 1500000

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

def gate (b : Bool) (x y : V) : V := if b then x + y + y else x + y

theorem difference (b : Bool) (x y a d : V) :
    gate b (x-a) (y-d) = gate b x y - gate b a d := by
  cases b <;> simp [gate] <;> abel

theorem recover (x y : V) :
    let u := gate false x y
    let v := gate true x y
    (u-(v-u), v-u) = (x,y) := by
  simp [gate]

theorem halve (odd : (2:F) ≠ 0) (U : Submodule F V) (v : V) :
    v + v ∈ U ↔ v ∈ U := by
  constructor
  · intro h
    have a := U.smul_mem (2:F)⁻¹ h
    rwa [← two_smul F v,inv_smul_smul₀ odd] at a
  · exact fun h => U.add_mem h h

theorem first (odd : (2:F) ≠ 0) (U V' : Submodule F V) (b : Bool) (z : V) :
    (∃ x ∈ U, ∃ y ∈ V', gate b x y = z) ↔ z ∈ U ⊔ V' := by
  rw [Submodule.mem_sup]
  cases b
  · simp [gate]
  · constructor
    · rintro ⟨x,hx,y,hy,rfl⟩
      exact ⟨x,hx,y+y,V'.add_mem hy hy,by simp [gate,add_assoc]⟩
    · rintro ⟨x,hx,y,hy,rfl⟩
      refine ⟨x,hx,(2:F)⁻¹ • y,V'.smul_mem _ hy,?_⟩
      rw [gate,ite_eq_left rfl,add_assoc,← two_smul F,smul_inv_smul₀ odd]

theorem second (odd : (2:F) ≠ 0) (U V' : Submodule F V) (b : Bool) (z : V) :
    (∃ x ∈ U, ∃ y ∈ V', gate b x y = 0 ∧ gate (!b) x y = z) ↔ z ∈ U ⊓ V' := by
  cases b
  · constructor
    · rintro ⟨x,hx,y,hy,h,rfl⟩
      change x + y = 0 at h
      have a : y = -x := eq_neg_of_add_eq_zero_left (by rw [add_comm,h])
      change x + y + y ∈ U ⊓ V'
      rw [h,zero_add]
      exact ⟨a.symm ▸ U.neg_mem hx,hy⟩
    · intro h
      exact ⟨-z,U.neg_mem h.1,z,h.2,by simp [gate]⟩
  · constructor
    · rintro ⟨x,hx,y,hy,h,rfl⟩
      change x + y + y = 0 at h
      have a : y + y = -x := by
        apply eq_neg_of_add_eq_zero_left
        rw [add_comm,← add_assoc,h]
      have b : y ∈ U := (halve odd U y).mp (a.symm ▸ U.neg_mem hx)
      change x + y ∈ U ⊓ V'
      rw [eq_neg_of_add_eq_zero_left h]
      exact ⟨U.neg_mem b,V'.neg_mem hy⟩
    · intro h
      exact ⟨z+z,U.add_mem h.1 h.1,-z,V'.neg_mem h.2,by simp [gate,add_assoc]⟩

theorem local_image (odd : (2:F) ≠ 0) (U V' : Submodule F V) (a s : Bool) (z : V) :
    (∃ x ∈ U, ∃ y ∈ V', (a ≠ s → gate s x y = 0) ∧ gate a x y = z) ↔
      z ∈ (if Bool.xor a s then U ⊓ V' else U ⊔ V') := by
  cases a <;> cases s
  · simpa using first odd U V' false z
  · simpa using second odd U V' true z
  · simpa using second odd U V' false z
  · simpa using first odd U V' true z

end CST2.TensorGate
#print axioms CST2.TensorGate.difference
#print axioms CST2.TensorGate.recover
#print axioms CST2.TensorGate.halve
#print axioms CST2.TensorGate.first
#print axioms CST2.TensorGate.second
#print axioms CST2.TensorGate.local_image
