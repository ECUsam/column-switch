import RowSpan
import Affine
import Retain
import Core

/-! A whole-leaf equation is a family of scalar coordinate tests in W.
If restricting to its matches preserves the dimension increment, it holds
on every non-isolated point of the current set. -/
open Module Finset
open scoped Classical
noncomputable section
namespace CST2.LeafTest
open CST2.Affine Growth RowSpan Retain Isolated
set_option maxHeartbeats 600000
variable {E P I V U : Type} [Field E] [AddCommGroup V] [Module E V]
  [AddCommGroup U] [Module E U]
  {r : P → E} {y : P → V} {D : I → V →ₗ[E] U}
  {F₀ F₁ : I → U} {present : Finset I} {s : Finset P} {i : I}

theorem linear_residual (r : P → E) (y : P → V) (d : V →ₗ[E] U)
    (u v : U) (ℓ : U →ₗ[E] E) :
    (fun x => ℓ (d (y x) - ((1-r x) • u + r x • v))) ∈ space r y := by
  have h := (space r y).sub_mem (msg_mem r y (ℓ.comp d))
    ((space r y).add_mem
      ((space r y).smul_mem (ℓ u) ((space r y).sub_mem (one_mem r y) (coord_mem r y)))
      ((space r y).smul_mem (ℓ v) (coord_mem r y)))
  convert h using 1
  funext x
  simp only [map_sub, map_add, map_smul, smul_eq_mul, LinearMap.comp_apply,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, mul_comm]

/-- Transfer a whole-vector agreement by testing every scalar component. -/
theorem transfer {x : P} (hi : i ∈ present)
    (h : ∀ f ∈ van (space r y) (keep (hit r y D F₀ F₁ present) i s), f x = 0) :
    hit r y D F₀ F₁ present i x := by
  refine ⟨hi, sub_eq_zero.mp (dual_zero (E := E) ?_)⟩
  intro ℓ
  apply h (fun z => ℓ (D i (y z) - ((1-r z) • F₀ i + r z • F₁ i)))
  refine van_mem.mpr ⟨linear_residual .., ?_⟩
  intro z hz
  rw [(mem_keep.mp hz).2.2, sub_self, map_zero]

theorem keep_sub {H : I → P → Prop} : keep H i s ⊆ s :=
  fun _ hx => (mem_keep.mp hx).1

theorem present_of_nonempty (h : (keep (hit r y D F₀ F₁ present) i s).Nonempty) :
    i ∈ present := by
  obtain ⟨_,hx⟩ := h
  exact (mem_keep.mp hx).2.1

theorem rk_empty [Fintype P] (W : Submodule E (P → E)) : rk W ∅ = 0 := by
  have he : van W ∅ = W := by ext; simp [van_mem]
  rw [rk, he, Nat.sub_self]

theorem gap_empty [Fintype P] (r : P → E) (W : Submodule E (P → E)) :
    gap r W ∅ = 0 := by rw [gap, rk_empty, rk_empty, Nat.sub_self]

variable [Fintype I] [Fintype P] {Z : ℕ}

/-- If more than Z leaves preserve positive growth, their common core
is affine. Counting that core and the isolated points costs at most n+d. -/
theorem blocking (hr : Function.Injective r)
    (hn : ∀ x, NoLift r y D F₀ F₁ present x)
    (hdist : ∀ h : Finset I, Z < h.card → ∀ a b : V, (∀ i ∈ h, D i a = D i b) → a = b)
    {h : Finset I} (hh : Z < h.card)
    (hg : ∀ i ∈ h, gap r (space r y) s ≤
        gap r (space r y) (keep (hit r y D F₀ F₁ present) i s))
    (hp : ∀ i ∈ h, 0 < gap r (space r y) (keep (hit r y D F₀ F₁ present) i s)) :
    s.card ≤ Fintype.card I + finrank E (space r y) := by
  let W := space r y
  let C := s.filter (fun x => ¬ isolated W s x)
  have hc : C.card ≤ Fintype.card I := by
    apply Affine.common hr (fun x _ => hn x) hdist hh
    intro i hi x hx
    have hk : (keep (hit r y D F₀ F₁ present) i s).Nonempty := by
      by_contra he
      have t := hp i hi
      rw [not_nonempty_iff_eq_empty.mp he, gap_empty] at t
      exact Nat.lt_irrefl _ t
    obtain ⟨hs,hne⟩ := mem_filter.mp hx
    apply transfer (s := s) (present_of_nonempty hk)
    exact fun _ hf => Core.vanish hr keep_sub (hg i hi) hs hne hf
  have hs : s ⊆ C ∪ s.filter (isolated W s) := by
    intro x hx
    by_cases h : isolated W s x
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,h⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add hc (Isolated.card_le W s)))

end CST2.LeafTest
#print axioms CST2.LeafTest.linear_residual
#print axioms CST2.LeafTest.transfer
#print axioms CST2.LeafTest.keep_sub
#print axioms CST2.LeafTest.present_of_nonempty
#print axioms CST2.LeafTest.rk_empty
#print axioms CST2.LeafTest.gap_empty
#print axioms CST2.LeafTest.blocking
