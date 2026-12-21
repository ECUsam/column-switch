import LeafTest
import LowRank

/-! Filtering two different dimensions of the same set of points. -/
open Module Finset
open scoped Classical
noncomputable section
namespace CST2.RankFilter
open CST2.Affine Growth RowSpan Retain LeafTest
set_option maxHeartbeats 700000

variable {E P I V U : Type} [Field E] [AddCommGroup V] [Module E V]
  [AddCommGroup U] [Module E U] [Fintype I] [Fintype P]
  {r : P → E} {y : P → V} {D : I → V →ₗ[E] U}
  {F₀ F₁ : I → U} {present : Finset I} {Z T : ℕ}

def Dist (D : I → V →ₗ[E] U) (Z : ℕ) : Prop :=
  ∀ h : Finset I, Z < h.card → ∀ a b : V, (∀ i ∈ h, D i a = D i b) → a = b

/-- The folded agreements are computed on the actual common presence mask. -/
def Near (r : P → E) (y : P → V) (D : I → V →ₗ[E] U)
    (F₀ F₁ : I → U) (present : Finset I) (T : ℕ) : Prop :=
  ∀ x, T ≤ (univ.filter (fun i => hit r y D F₀ F₁ present i x)).card

theorem ordinary (hr : Function.Injective r) (hZT : Z < T) (hT : T ≤ Fintype.card I)
    (hm : Near r y D F₀ F₁ present T)
    (hn : ∀ x, NoLift r y D F₀ F₁ present x) (hdist : Dist D Z) :
    (Fintype.card P : ℚ) ≤ Fintype.card I *
      (((Fintype.card I : ℚ) - Z)/(T - Z : ℚ)) ^ (finrank E (space r y) - 2) := by
  let W := space r y
  let H := hit r y D F₀ F₁ present
  let p := fun u => rk W u - 2
  have hb : ∀ u ⊆ univ, p u = 0 → u.card ≤ Fintype.card I := by
    intro u _ hp
    have hd : rk W u ≤ 2 := Nat.sub_eq_zero_iff_le.mp hp
    apply Affine.bound hr (fun x _ => hn x)
    apply Affine.of_dual hr
    intro ℓ
    exact low_rank hr (one_mem r y) (coord_mem r y) hd _ (msg_mem r y ℓ)
  have hh : ∀ u ⊆ univ, Fintype.card I < u.card → 0 < p u →
      (high H p u).card ≤ Z := by
    intro u _ hbig hpos
    by_contra! hmany
    apply hbig.not_ge
    apply Affine.common hr (fun x _ => hn x) hdist hmany
    intro i hi x hx
    have hp := mem_high.mp hi
    dsimp only [p] at hp hpos
    have he := van_eq_of_rank (W := W) (s := u) (u := keep H i u) keep_sub (by omega)
    have hne : (keep H i u).Nonempty := by
      by_contra hn'
      rw [not_nonempty_iff_eq_empty.mp hn', rk_empty] at hp
      omega
    apply transfer (s := u) (present_of_nonempty hne)
    intro f hf
    exact (van_mem.mp (show f ∈ van W u from he ▸ hf)).2 x hx
  have h := bound_pos H hZT hT hm univ p (Fintype.card I) hb hh
  simp only [p, rk_univ, card_univ] at h
  exact h

theorem high_growth (hr : Function.Injective r)
    (hn : ∀ x, NoLift r y D F₀ F₁ present x) (hdist : Dist D Z)
    (u : Finset P) (hbig : Fintype.card I + finrank E (space r y) < u.card)
    (hpos : 0 < gap r (space r y) u) :
    (high (hit r y D F₀ F₁ present) (gap r (space r y)) u).card ≤ Z := by
  by_contra! hmany
  apply hbig.not_ge
  exact blocking hr hn hdist hmany (fun _ hi => mem_high.mp hi)
    (fun _ hi => lt_of_lt_of_le hpos (mem_high.mp hi))

theorem dim_two (hr : Function.Injective r) (y : P → V) (hP : 2 ≤ Fintype.card P) :
    2 ≤ finrank E (space r y) := by
  have h : 1 < (univ : Finset P).card := by rw [card_univ]; exact hP
  obtain ⟨x,hx,z,hz,hxz⟩ := one_lt_card.mp h
  have h := rk_two hr (one_mem r y) (coord_mem r y) hx hz (Ne.symm hxz)
  rw [rk_univ] at h
  exact h

end CST2.RankFilter
#print axioms CST2.RankFilter.ordinary
#print axioms CST2.RankFilter.high_growth
#print axioms CST2.RankFilter.dim_two
