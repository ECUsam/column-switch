import V17LoadRows
import V16Races
import Mathlib.Data.Finset.Powerset

/-! Count unordered label pairs independently on the selected rows.
The embedding of the messages is shared by every selected row. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.V17Index
open V17Load ProductAverage
set_option maxHeartbeats 2200000

abbrev Edge (l : ℕ) := ↥(powersetCard 2 (univ : Finset (Fin (l+1))))

variable {l : ℕ}

theorem endpoints (p : Edge l) :
    ∃ e : Fin (l+1) × Fin (l+1), e.1 ≠ e.2 ∧ p.val = {e.1,e.2} := by
  obtain ⟨i,j,hij,he⟩ := card_eq_two.mp (mem_powersetCard.mp p.property).2
  exact ⟨(i,j),hij,he⟩

def ends (p : Edge l) := Classical.choose (endpoints p)

theorem distinct (p : Edge l) : (ends p).1 ≠ (ends p).2 :=
  (Classical.choose_spec (endpoints p)).1

theorem pair {H : Type} (D : Fin (l+1) → H) (x y : Fin (l+1)) (h : x ≠ y)
    (e : D x = D y) : ∃ p : Edge l, D (ends p).1 = D (ends p).2 := by
  let p : Edge l := ⟨{x,y},mem_powersetCard.mpr ⟨subset_univ _,card_pair h⟩⟩
  have hp : p.val = {(ends p).1,(ends p).2} := (Classical.choose_spec (endpoints p)).2
  have same (j : Fin (l+1)) (hj : j ∈ p.val) : D j = D y := by
    change j ∈ ({x,y}: Finset (Fin (l+1))) at hj
    rcases mem_insert.mp hj with rfl|hy
    · exact e
    · exact congrArg D (mem_singleton.mp hy)
  exact ⟨p,(same _ (by rw [hp]; simp)).trans (same _ (by rw [hp]; simp)).symm⟩

variable {M H I B : Type} (A : I → M → H) (S : Finset I)

def assigned (p : S → Edge l) : Prop :=
  ∃ f : Fin (l+1) ↪ M, ∀ i : S, A i.val (f (ends (p i)).1) = A i.val (f (ends (p i)).2)

theorem label [Fintype I] {R : Finset M} (hl : R.card = l+1)
    (h : S ⊆ rows A R) : ∃ p : S → Edge l, assigned A S p := by
  let e : Fin (l+1) ≃ R := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,hl])).symm
  let f : Fin (l+1) ↪ M := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ R))
  have fix (x : R) : f (e.symm x) = x.val := congrArg Subtype.val (e.apply_symm_apply x)
  have choose (i : S) : ∃ p : Edge l, A i.val (f (ends p).1) = A i.val (f (ends p).2) := by
    obtain ⟨x,hx,y,hy,hxy,hA⟩ := (mem_rows A R _).mp (h i.property)
    have ne : e.symm ⟨x,hx⟩ ≠ e.symm ⟨y,hy⟩ :=
      fun he => hxy (congrArg Subtype.val (e.symm.injective he))
    apply pair (fun z => A i.val (f z)) _ _ ne
    rw [fix,fix]
    exact hA
  exact ⟨fun i => Classical.choose (choose i),f,fun i => Classical.choose_spec (choose i)⟩

theorem possibilities (l : ℕ) :
    Fintype.card (S → Edge l) = ((l+1).choose 2)^S.card := by
  rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_coe,card_powersetCard,card_univ,
    Fintype.card_fin]

end CST2.V17Index
