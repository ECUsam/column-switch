import TripleScore

/-! A line through two list members has disjoint hit sets off its
constant coordinates. This gives the effective cap h before removing
the two designated points. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.TripleLines
open TripleScore
set_option maxHeartbeats 1600000

variable {X J A : Type} [Fintype J] (word : X → J → A) {Z T : ℕ}

def equal (x y : X) : Finset J := univ.filter fun j => word x j = word y j

def cap (n T Z : ℕ) := (n-Z) / (T-Z)

theorem short (hit : X → Finset J) (l : Finset X) (x y : X) (hx : x ∈ l)
    (hp : (equal word x y).card ≤ Z) (hT : Z < T)
    (hh : ∀ u, T ≤ (hit u).card)
    (hc : ∀ u v j, j ∈ hit u → j ∈ hit v → word u j = word v j)
    (hl : ∀ u ∈ l, ∀ v ∈ l, u ≠ v → ∀ j, word u j = word v j → word x j = word y j) :
    l.card ≤ cap (Fintype.card J) T Z := by
  let e := equal word x y
  let good := fun u => hit u \ e
  have dis : (l:Set X).PairwiseDisjoint good := by
    intro u hu v hv hne
    apply disjoint_left.mpr
    intro j hj hk
    have he := hl u hu v hv hne j (hc u v j (mem_sdiff.mp hj).1 (mem_sdiff.mp hk).1)
    exact (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ _,he⟩)
  have hs : l.biUnion good ⊆ univ \ e := by
    intro j hj
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp hj
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hu).2⟩
  have h₁ := card_le_card hs
  rw [card_biUnion dis,card_sdiff_of_subset (subset_univ _),card_univ] at h₁
  have h₂ (u : X) : T ≤ (good u).card + e.card := by
    have hi : hit u ⊆ good u ∪ e := by
      intro j hj
      by_cases h : j ∈ e
      · exact mem_union.mpr (.inr h)
      exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨hj,h⟩))
    exact (hh u).trans ((card_le_card hi).trans (card_union_le _ _))
  have h₃ := sum_le_sum (s:=l) (fun u _ => h₂ u)
  rw [sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_id] at h₃
  have h₄ : Z - e.card ≤ l.card * (Z - e.card) :=
    Nat.le_mul_of_pos_left _ (card_pos.mpr ⟨x,hx⟩)
  change e.card ≤ Z at hp
  have h₅ := Nat.mul_le_mul_left l.card hp
  have h₆ := card_le_univ e
  unfold cap
  apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hT)).mpr
  rw [Nat.mul_sub] at h₄ ⊢
  omega

theorem exceptional {x y : X} (l : Finset X) (hx : x ∈ l) (hy : y ∈ l)
    (hne : y ≠ x) (h : l.card ≤ cap (Fintype.card J) T Z) :
    ((l.erase x).erase y).card ≤ cap (Fintype.card J) T Z - 2 := by
  rw [card_erase_of_mem (mem_erase.mpr ⟨hne,hy⟩),card_erase_of_mem hx]
  omega

theorem indicators (x y : X) :
    (∑ j, if word x j = word y j then (1:ℤ) else 0) = ((equal word x y).card:ℤ) := by
  rw [← sum_filter]
  simp [equal]

end CST2.TripleLines
#print axioms CST2.TripleLines.short
#print axioms CST2.TripleLines.exceptional
#print axioms CST2.TripleLines.indicators
