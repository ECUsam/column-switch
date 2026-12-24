import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card

/-! Finite double counting for the all-replies bound. -/
noncomputable section
open Finset
namespace RationalSwitch.Good
open scoped Classical

/-- Lower and upper bounds on the degrees of a bipartite incidence relation.
The left vertices can be challenges with post-challenge witnesses. -/
theorem incidence {α β : Type} {m M : ℕ} (X : Finset α) (Y : Finset β)
    (rel : α → β → Prop) [∀ x y, Decidable (rel x y)]
    (lo : ∀ x ∈ X, m ≤ #{y ∈ Y | rel x y})
    (hi : ∀ y ∈ Y, #{x ∈ X | rel x y} ≤ M) :
    X.card * m ≤ Y.card * M := by
  calc
    X.card * m = ∑ _x ∈ X, m := by simp
    _ ≤ ∑ x ∈ X, #{y ∈ Y | rel x y} := sum_le_sum lo
    _ = ∑ y ∈ Y, #{x ∈ X | rel x y} := by
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ ∑ _y ∈ Y, M := sum_le_sum hi
    _ = _ := by simp

variable {n b r : ℕ}

/-- Deterministic one-point puncture condition. -/
def Punctures (b r : ℕ) (bad : Finset (Fin n) → Prop) : Prop :=
  ∀ S, bad S → b + r < S.card →
    S.card - r ≤ #{x ∈ S | bad (S.erase x)}

/-- Every bad support contains many bad minimal subsets, with no factorial
loss. Each minimal subset misses exactly j of the original coordinates. -/
theorem manySubsets {bad : Finset (Fin n) → Prop} (hdel : Punctures b r bad)
    (j : ℕ) (S : Finset (Fin n)) (hS : bad S) (hs : S.card = b + r + j) :
    Nat.choose (b + j) b ≤ #{R ∈ powersetCard (b + r) S | bad R} := by
  induction j generalizing S with
  | zero =>
    simp only [Nat.add_zero, Nat.choose_self]
    exact card_pos.mpr ⟨S, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨Subset.rfl, hs⟩, hS⟩⟩
  | succ j ih =>
    let X := S.filter fun x => bad (S.erase x)
    let Y := (powersetCard (b + r) S).filter bad
    have lo : ∀ x ∈ X, Nat.choose (b + j) b ≤ #{R ∈ Y | x ∉ R} := by
      intro x hx
      obtain ⟨hxS, hbad⟩ := mem_filter.mp hx
      refine (ih (S.erase x) hbad ?_).trans (card_le_card ?_)
      · rw [card_erase_of_mem hxS]
        omega
      intro R hR
      obtain ⟨hR, hb⟩ := mem_filter.mp hR
      obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hR
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨hsub.trans (erase_subset _ _), hc⟩, hb⟩, fun hxR => notMem_erase x S (hsub hxR)⟩
    have hi : ∀ R ∈ Y, #{x ∈ X | x ∉ R} ≤ j + 1 := by
      intro R hR
      obtain ⟨hsub, hc⟩ := mem_powersetCard.mp (mem_filter.mp hR).1
      have hsize : (S \ R).card = j + 1 := by
        rw [card_sdiff_of_subset hsub]
        omega
      rw [← hsize]
      apply card_le_card
      intro x hx
      exact mem_sdiff.mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).1, (mem_filter.mp hx).2⟩
    have hX : b + j + 1 ≤ X.card := by
      have h := hdel S hS (by omega)
      exact le_trans (by omega) h
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos j)
    calc
      _ = Nat.choose (b + j) b * (b + j + 1) := by
        rw [Nat.choose_mul_succ_eq]
        rw [show b + j + 1 - b = j + 1 by omega, Nat.add_succ]
      _ ≤ Nat.choose (b + j) b * X.card := Nat.mul_le_mul_left _ hX
      _ = X.card * Nat.choose (b + j) b := Nat.mul_comm _ _
      _ ≤ Y.card * (j + 1) := incidence X Y (fun x R => x ∉ R) lo hi

end RationalSwitch.Good
