import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Appendix A.2. For decreasing pivot indices p, choose positive integer
weights. The lines belonging to consecutive coordinates t-1 and t
cross at p(t)+1/2. Products clear all denominators simultaneously. -/
namespace CST2.DirectionWeights
open Finset

variable {m k : ℕ} (p : Fin k → Fin m)

def num (t : Fin k) : ℕ := 2 * ((p t).val + t.val + 1) + 1

def factor (i t : Fin k) : ℕ :=
  if t ≤ i then num p t else num p t + 2

def weight (i : Fin k) : ℕ := ∏ t, factor p i t

theorem factor_pos (i t : Fin k) : 0 < factor p i t := by
  unfold factor num
  split <;> omega

theorem weight_pos (i : Fin k) : 0 < weight p i :=
  prod_pos fun t _ => factor_pos p i t

theorem adjacent {i t : Fin k} (hit : i.val + 1 = t.val) :
    ∃ r : ℕ, 0 < r ∧ weight p i = (num p t + 2) * r ∧ weight p t = num p t * r := by
  have same : ∏ u ∈ univ.erase t, factor p i u = ∏ u ∈ univ.erase t, factor p t u := by
    apply prod_congr rfl
    intro u hu
    have h := (mem_erase.mp hu).1
    unfold factor
    simp only [show u ≤ i ↔ u ≤ t by omega]
  refine ⟨∏ u ∈ univ.erase t, factor p t u, prod_pos fun u _ => factor_pos p t u, ?_, ?_⟩
  · unfold weight
    rw [← mul_prod_erase univ (factor p i) (mem_univ t), same]
    simp only [factor, ite_eq_right (show ¬t ≤ i by omega)]
  · unfold weight
    rw [← mul_prod_erase univ (factor p t) (mem_univ t)]
    simp only [factor, ite_eq_left (le_refl t)]

def score (j i : Fin k) := ((p j).val + i.val + 2) * weight p i

theorem cross (hp : StrictAnti p) {i t : Fin k} (hit : i.val + 1 = t.val) (j : Fin k) :
    (t ≤ j → score p j i < score p j t) ∧ (j < t → score p j t < score p j i) := by
  obtain ⟨r,hr,hi,ht⟩ := adjacent p hit
  let x := (p j).val + i.val + 2
  have add : (p j).val + t.val + 2 = x + 1 := by unfold x; omega
  have left : score p j i = (x * num p t + x * 2) * r := by
    unfold score
    rw [hi, ← Nat.mul_assoc, Nat.mul_add]
  have right : score p j t = (x * num p t + num p t) * r := by
    unfold score
    rw [add, ht, ← Nat.mul_assoc, Nat.succ_mul]
  rw [left,right]
  constructor
  · intro h
    have h' := hp.antitone h
    apply Nat.mul_lt_mul_of_pos_right _ hr
    unfold num x
    omega
  · intro h
    have h' := hp h
    apply Nat.mul_lt_mul_of_pos_right _ hr
    unfold num x
    omega

theorem improve (hp : StrictAnti p) (j i : Fin k) (hne : i ≠ j) :
    ∃ t, score p j i < score p j t := by
  rcases lt_or_gt_of_ne hne with h|h
  · let t : Fin k := ⟨i.val + 1, by omega⟩
    exact ⟨t,(cross p hp (i:=i) (t:=t) rfl j).1 (by change i.val + 1 ≤ j.val; omega)⟩
  · let t : Fin k := ⟨i.val - 1, by omega⟩
    exact ⟨t,(cross p hp (i:=t) (t:=i) (by change i.val - 1 + 1 = i.val; omega) j).2 h⟩

theorem leader (hp : StrictAnti p) (j i : Fin k) (hne : i ≠ j) :
    score p j i < score p j j := by
  obtain ⟨s,_,hs⟩ := exists_max_image univ (score p j) ⟨j,mem_univ _⟩
  have he : s = j := by
    by_contra h
    obtain ⟨u,hu⟩ := improve p hp j s h
    exact hu.not_ge (hs u (mem_univ _))
  subst s
  obtain ⟨u,hu⟩ := improve p hp j i hne
  exact hu.trans_le (hs u (mem_univ _))

theorem weights (hp : StrictAnti p) :
    ∃ w : Fin k → ℕ, (∀ i, 0 < w i) ∧ ∀ j i, i ≠ j →
      ((p j).val + i.val + 2) * w i < ((p j).val + j.val + 2) * w j :=
  ⟨weight p, weight_pos p, leader p hp⟩

end CST2.DirectionWeights
#print axioms CST2.DirectionWeights.factor_pos
#print axioms CST2.DirectionWeights.weight_pos
#print axioms CST2.DirectionWeights.adjacent
#print axioms CST2.DirectionWeights.cross
#print axioms CST2.DirectionWeights.improve
#print axioms CST2.DirectionWeights.leader
#print axioms CST2.DirectionWeights.weights
