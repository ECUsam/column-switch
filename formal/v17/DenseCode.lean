import DenseList
import DenseAffine

/-! Scalar Dense16 over an arbitrary field. The inputs are now the
zero cap on nonzero differences and the total score cap for a
nonzero first difference and a second outside its scalar span. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.DenseCode
open DenseAffine TripleLines
set_option maxHeartbeats 1800000

variable {E M J : Type} [Field E] [AddCommGroup M] [Module E M] [Fintype J]
  (G : M →ₗ[E] (J → E)) {L n Z D T : ℕ}

theorem outside (x y z : M) (h : ¬through E x y z) (a : E) :
    z-x ≠ a • (y-x) := by
  intro he
  apply h
  exact ⟨a,by rw [← he]; simp⟩

theorem bound (s : Finset M) (hit : M → Finset J)
    (hn : Fintype.card J = n) (cut : DenseList.gap L n Z D T = true)
    (hh : ∀ x ∈ s, T ≤ (hit x).card)
    (hc : ∀ x ∈ s, ∀ y ∈ s, ∀ j, j ∈ hit x → j ∈ hit y → G x j = G y j)
    (hp : ∀ u, u ≠ 0 → (univ.filter fun j => G u j = 0).card ≤ Z)
    (ho : ∀ u v, u ≠ 0 → (∀ a : E, v ≠ a • u) →
      (∑ j : J, (3 - (({0,G u j,G v j} : Finset E).card:ℤ))) ≤ D) :
    s.card < L := by
  refine DenseList.list_bound s hit G (through E) hn cut hh hc ?_ (endpoints E)
    (fun x y _ => constant G x y) ?_
  · intro x _ y _ hxy
    have h := hp (x-y) (sub_ne_zero.mpr hxy)
    simpa only [equal,map_sub,Pi.sub_apply,sub_eq_zero] using h
  · intro x _ y _ hxy z _ hz
    rw [differences]
    exact ho _ _ (sub_ne_zero.mpr (Ne.symm hxy)) (outside x y z hz)

end CST2.DenseCode
#print axioms CST2.DenseCode.outside
#print axioms CST2.DenseCode.bound
