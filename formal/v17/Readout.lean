import Switch
import Mathlib.Algebra.BigOperators.Fin

/-! Coordinates of the discriminating functional in the paper's high-half-first
order. All weight vectors may be chosen after the direction is known. -/
open Polynomial Finset
open scoped Classical
noncomputable section
namespace CST2.Readout
variable {E : Type} [Field E] {n : ℕ}

abbrev Msg (E : Type) (n : ℕ) := (Fin n → E) × (Fin n → E)

def vec (A B : E) (x : Msg E n) : Fin (n+n) → E :=
  Fin.append (fun i => (Switch.transform A B (x.1 i,x.2 i)).1)
    (fun i => (Switch.transform A B (x.1 i,x.2 i)).2)

theorem vec_injective {A B : E} (ha : A ≠ 0) :
    Function.Injective (vec (n := n) A B) := by
  intro x y he
  have h : ∀ i, (x.1 i,x.2 i) = (y.1 i,y.2 i) := by
    intro i
    apply Switch.transform_injective A B ha
    apply Prod.ext
    · simpa only [vec, Fin.append_left] using congrFun he (Fin.castAdd n i)
    · simpa only [vec, Fin.append_right] using congrFun he (Fin.natAdd n i)
  exact Prod.ext (funext fun i => congrArg Prod.fst (h i))
    (funext fun i => congrArg Prod.snd (h i))

def score (A B : E) (h : Fin (n+n) → E) (x : Msg E n) : E :=
  ∑ i, vec A B x i * h i

def polynomial (h : Fin (n+n) → E) (w x : Msg E n) : E[X] :=
  Switch.reply w.1 w.2 x.1 x.2 (h ∘ Fin.castAdd n) (h ∘ Fin.natAdd n)

theorem from_coeffs (A B : E) (h : Fin (n+n) → E) (w x : Msg E n) :
    A * (polynomial h w x).coeff 3 + B * (polynomial h w x).coeff 4 = score A B h x := by
  unfold polynomial score
  rw [Switch.readout, Fin.sum_univ_add (fun i => vec A B x i * h i)]
  simp only [vec, Fin.append_left, Fin.append_right, Finset.sum_add_distrib,
    Function.comp_apply, mul_comm]

theorem collision_iff (A B : E) (h : Fin (n+n) → E) (x y : Msg E n) :
    score A B h x = score A B h y ↔
      ∑ i, (vec A B x - vec A B y) i * h i = 0 := by
  simp only [score, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]

/-- A full independent direction gives the exact pairwise upper bound 1/Q,
including when the seed-degree bound (M+1)/Q is vacuous. -/
theorem full_bound [Fintype E] {A : E} (ha : A ≠ 0) (B : E)
    {x y : Msg E n} (hxy : x ≠ y) :
    Fintype.card E * (univ.filter fun h : Fin (n+n) → E =>
      score A B h x = score A B h y).card ≤ Fintype.card (Fin (n+n) → E) := by
  let d := vec A B x - vec A B y
  have hd : d ≠ 0 := sub_ne_zero.mpr (fun he => hxy (vec_injective ha he))
  obtain ⟨j,hj⟩ : ∃ j, d j ≠ 0 := by
    by_contra! h
    exact hd (funext h)
  let S := univ.filter fun h : Fin (n+n) → E => score A B h x = score A B h y
  let shift := fun z : E × (Fin (n+n) → E) =>
    fun i => z.2 i + if i = j then z.1 else 0
  have eq (a : E) (h : Fin (n+n) → E) (hs : h ∈ S) :
      ∑ i, d i * shift (a,h) i = d j * a := by
    have hh : ∑ i, d i * h i = 0 := (collision_iff A B h x y).mp (mem_filter.mp hs).2
    simp [shift, mul_add, Finset.sum_add_distrib, hh]
  have hinj : Set.InjOn shift ↑((univ : Finset E) ×ˢ S) := by
    rintro ⟨a,h⟩ ha' ⟨a',h'⟩ ha'' he
    have hh := eq a h (mem_product.mp ha').2
    rw [he, eq a' h' (mem_product.mp ha'').2] at hh
    have haa : a' = a := mul_left_cancel₀ hj hh
    subst a'
    exact Prod.ext rfl (funext fun i => add_right_cancel (congrFun he i))
  have hc := card_le_card_of_injOn shift (s := (univ : Finset E) ×ˢ S)
    (t := univ) (by intro z _; exact mem_univ _) hinj
  rw [card_product, card_univ, card_univ] at hc
  exact hc

end CST2.Readout
#print axioms CST2.Readout.vec_injective
#print axioms CST2.Readout.from_coeffs
#print axioms CST2.Readout.collision_iff
#print axioms CST2.Readout.full_bound
