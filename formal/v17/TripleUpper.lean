import TripleBalance
import TripleLines

/-! The exceptional term in (16) is paid conditionally on the first
two positions, with those two points deleted before counting. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.TripleUpper
open TripleScore TripleBalance TripleLines
set_option maxHeartbeats 2600000
set_option maxRecDepth 6800

variable {X J A : Type} [Fintype J] (word : X → J → A) {D Z T : ℕ}

theorem fallback (x y z : X) (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x)
    (hp : ∀ x y, x ≠ y → (equal word x y).card ≤ Z) :
    total word x y z ≤ 3*(Z:ℤ) := by
  have he (u v : X) (h : u ≠ v) :
      (∑ j, if word u j = word v j then (1:ℤ) else 0) ≤ Z :=
    (indicators word u v).le.trans (Nat.cast_le.mpr (hp u v h))
  have hn : 0 ≤ (∑ j, if word x j = word y j ∧ word y j = word z j then (1:ℤ) else 0) :=
    sum_nonneg (fun _ _ => by split <;> omega)
  simp only [total,score,sum_sub_distrib,sum_add_distrib]
  linarith [he x y hxy,he y z hyz,he z x hzx]

variable [Fintype X]

def budget (L n Z T D : ℕ) : ℤ :=
  ((L:ℤ)-2)*D + (3*(Z:ℤ)-D)*((cap n T Z - 2:ℕ):ℤ)

def upper (L n Z T D : ℕ) : ℤ := (L:ℤ)*(L-1) * budget L n Z T D

/-- A separate exceptional set is allowed after each ordered pair.
No regularity, uniform line size, or disjointness of these sets is used. -/
theorem pair_bound (x y : X) (hxy : y ≠ x) (hD : D ≤ 3*Z)
    (hp : ∀ x y, x ≠ y → (equal word x y).card ≤ Z)
    (ex : Finset X) (he : ex.card ≤ cap (Fintype.card J) T Z - 2)
    (ho : ∀ z, z ≠ y → z ≠ x → z ∉ ex → total word x y z ≤ D) :
    (∑ z ∈ (univ.erase x).erase y, total word x y z) ≤
      budget (Fintype.card X) (Fintype.card J) Z T D := by
  let S := (univ.erase x).erase y
  have hδ : 0 ≤ 3*(Z:ℤ)-D := by omega
  have h (z : X) (hz : z ∈ S) : total word x y z ≤ D + (3*(Z:ℤ)-D)*bit ex z := by
    obtain ⟨hz₁,hz₂⟩ := mem_erase.mp hz
    have hzx := (mem_erase.mp hz₂).1
    by_cases hze : z ∈ ex
    · simp only [bit,ite_eq_left hze,mul_one]
      have := fallback word x y z (Ne.symm hxy) (Ne.symm hz₁) hzx hp
      omega
    · simpa [bit,hze] using ho z hz₁ hzx hze
  have hs : ∑ z ∈ S, bit ex z ≤ ((cap (Fintype.card J) T Z - 2:ℕ):ℤ) := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun i _ _ => (bit_bounds ex i).1)) ?_
    rw [mass]
    exact Nat.cast_le.mpr he
  have hc : (S.card:ℤ) = (Fintype.card X:ℤ)-2 := by
    have hy : y ∈ univ.erase x := mem_erase.mpr ⟨hxy,mem_univ _⟩
    have ha : 0 < (univ.erase x).card := card_pos.mpr ⟨_,hy⟩
    have hb : 0 < (univ:Finset X).card := card_pos.mpr ⟨x,mem_univ _⟩
    unfold S
    rw [card_erase_of_mem hy,Nat.cast_sub ha,card_erase_of_mem (mem_univ x),
        Nat.cast_sub hb,card_univ]
    ring
  have ht := sum_le_sum h
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,hc,← mul_sum] at ht
  exact ht.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hs hδ))

theorem upper_bound (hit : X → Finset J) (line : X → X → Finset X)
    (hp : ∀ x y, x ≠ y → (equal word x y).card ≤ Z)
    (hT : Z < T) (hD : D ≤ 3*Z) (hh : ∀ x, T ≤ (hit x).card) (hc : consistent hit word)
    (he : ∀ x y, x ∈ line x y ∧ y ∈ line x y)
    (hl : ∀ x y, x ≠ y → ∀ u ∈ line x y, ∀ v ∈ line x y, u ≠ v →
      ∀ j, word u j = word v j → word x j = word y j)
    (ho : ∀ x y, x ≠ y → ∀ z, z ∉ line x y → total word x y z ≤ D) :
    ordered (total word) ≤ upper (Fintype.card X) (Fintype.card J) Z T D := by
  let B := budget (Fintype.card X) (Fintype.card J) Z T D
  have h (x y : X) (hy : y ∈ univ.erase x) :
      (∑ z ∈ (univ.erase x).erase y, total word x y z) ≤ B := by
    have hne := (mem_erase.mp hy).1
    obtain ⟨hx,hy'⟩ := he x y
    have hsize := short word hit (line x y) x y hx (hp x y (Ne.symm hne)) hT hh hc
      (hl x y (Ne.symm hne))
    refine pair_bound word x y hne hD hp _ (exceptional (line x y) hx hy' hne hsize) ?_
    intro z hzy hzx hz
    exact ho x y (Ne.symm hne) z (fun h' => hz (mem_erase.mpr ⟨hzy,mem_erase.mpr ⟨hzx,h'⟩⟩))
  unfold ordered
  refine le_trans (sum_le_sum (fun x _ => sum_le_sum (h x))) ?_
  have hs (x : X) : (∑ _y ∈ univ.erase x, B) = ((Fintype.card X:ℤ)-1)*B := by
    have hb : 0 < (univ:Finset X).card := card_pos.mpr ⟨x,mem_univ _⟩
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ x),Nat.cast_sub hb,card_univ,Nat.cast_one]
  simp only [hs,sum_const,nsmul_eq_mul,card_univ,upper,B,mul_assoc,le_refl]

end CST2.TripleUpper
#print axioms CST2.TripleUpper.fallback
#print axioms CST2.TripleUpper.pair_bound
#print axioms CST2.TripleUpper.upper_bound
