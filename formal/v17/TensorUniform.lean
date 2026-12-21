import TensorImage
import Mathlib.Data.Fintype.Pi

/-! Equal-fiber form of Appendix E.1. The initial uniform sample is a
product of arbitrary translated input spaces. Condition on all earlier
outputs of one feasible vector r. The current output has exactly the
stated affine support. Translation gives a bijection between any two
fibers over that support, including for zero-dimensional directions. -/
open scoped Classical
noncomputable section
namespace CST2.TensorUniform
open Tensor TensorMask TensorImage
set_option maxHeartbeats 2500000
set_option maxRecDepth 5500
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] {n : ℕ}
  (U : Word Bool n → Submodule F V) (a s : Word Bool n) (o r : Word Bool n → V)

def inside (x : Word Bool n → V) := ∀ j, x j - o j ∈ U j

def same (x : Word Bool n → V) := ∀ j, earlier s a j → encode x j = encode r j

abbrev Fiber (z : V) := {x : Word Bool n → V //
  inside U o x ∧ same a s r x ∧ encode x a = z}

theorem add (x y : Word Bool n → V) (j : Word Bool n) :
    encode (x+y) j = encode x j + encode y j := by
  apply sub_eq_iff_eq_add.mp
  rw [← TensorImage.sub,add_sub_cancel_right]

theorem plus (x d : Word Bool n → V) (hx : inside U o x) (hs : same a s r x)
    (hd : ∀ j, d j ∈ U j) (he : silent s a d) :
    inside U o (x+d) ∧ same a s r (x+d) := by
  constructor
  · intro j
    rw [Pi.add_apply,add_sub_right_comm]
    exact (U j).add_mem (hx j) (hd j)
  · intro j hj
    rw [add,he j hj,add_zero,hs j hj]

theorem minus (x d : Word Bool n → V) (hx : inside U o x) (hs : same a s r x)
    (hd : ∀ j, d j ∈ U j) (he : silent s a d) :
    inside U o (x-d) ∧ same a s r (x-d) := by
  constructor
  · intro j
    rw [Pi.sub_apply,sub_right_comm]
    exact (U j).sub_mem (hx j) (hd j)
  · intro j hj
    rw [TensorImage.sub,he j hj,sub_zero,hs j hj]

variable {U a s o r}
theorem support (odd : (2:F) ≠ 0) (hr : inside U o r) (a s : Word Bool n) (z : V) :
    Nonempty (Fiber U a s o r z) ↔ z - encode r a ∈ direction U a s := by
  rw [← TensorImage.image odd]
  constructor
  · rintro ⟨⟨x,hx,hs,hz⟩⟩
    refine ⟨x-r,?_,?_,by rw [TensorImage.sub,hz]⟩
    · intro j
      rw [Pi.sub_apply,← sub_sub_sub_cancel_right (x j) (r j) (o j)]
      exact (U j).sub_mem (hx j) (hr j)
    · intro j hj
      rw [TensorImage.sub,hs j hj,sub_self]
  · rintro ⟨d,hd,he,hz⟩
    obtain ⟨l,h⟩ := plus U a s o r r d hr (fun _ _ => rfl) hd he
    exact ⟨⟨r+d,l,h,by rw [add,hz,add_sub_cancel]⟩⟩

theorem fibers (odd : (2:F) ≠ 0) {z v : V}
    (hz : z - encode r a ∈ direction U a s)
    (hv : v - encode r a ∈ direction U a s) (o : Word Bool n → V) :
    Nonempty (Fiber U a s o r z ≃ Fiber U a s o r v) := by
  have delta := (direction U a s).sub_mem hv hz
  rw [sub_sub_sub_cancel_right] at delta
  obtain ⟨d,hd,he,h⟩ := (TensorImage.image odd U a s _).mpr delta
  refine ⟨{
    toFun := fun x => ⟨x.val+d,?_⟩
    invFun := fun x => ⟨x.val-d,?_⟩
    left_inv := fun x => Subtype.ext (add_sub_cancel_right x.val d)
    right_inv := fun x => Subtype.ext (sub_add_cancel x.val d) }⟩
  · obtain ⟨l,g⟩ := plus U a s o r _ _ x.property.1 x.property.2.1 hd he
    exact ⟨l,g,by rw [add,x.property.2.2,h,add_sub_cancel]⟩
  · obtain ⟨l,g⟩ := minus U a s o r _ _ x.property.1 x.property.2.1 hd he
    exact ⟨l,g,by rw [TensorImage.sub,x.property.2.2,h,sub_sub_cancel]⟩

theorem uniform [Fintype V] (odd : (2:F) ≠ 0) (hr : inside U o r) (a s : Word Bool n) :
    ∃ m : ℕ, 0 < m ∧ ∀ z, Fintype.card (Fiber U a s o r z) =
      if z - encode r a ∈ direction U a s then m else 0 := by
  have center : encode r a - encode r a ∈ direction U a s := by simp
  refine ⟨Fintype.card (Fiber U a s o r (encode r a)),
    Fintype.card_pos_iff.mpr ((support odd hr a s _).mpr center),?_⟩
  intro z
  split
  · rename_i hz
    exact Fintype.card_congr (Classical.choice (fibers odd hz center o))
  · rename_i hz
    exact Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp (fun h =>
      hz ((support odd hr a s _).mp h)))

end CST2.TensorUniform
#print axioms CST2.TensorUniform.add
#print axioms CST2.TensorUniform.plus
#print axioms CST2.TensorUniform.minus
#print axioms CST2.TensorUniform.support
#print axioms CST2.TensorUniform.fibers
#print axioms CST2.TensorUniform.uniform
