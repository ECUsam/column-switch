import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-! The finite Johnson bound. The sets of positions can be arbitrary
subsets of the true hits. In particular, the center may be partial. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.CodeJohnson
set_option maxHeartbeats 1400000

variable {ι V : Type} [DecidableEq ι] {n Z T L : ℕ}

def weight (s : Finset V) (hit : V → Finset ι) (i : ι) : ℕ :=
  ∑ v ∈ s, if i ∈ hit v then 1 else 0

omit [DecidableEq ι] in
theorem trim (s : Finset V) (hit : V → Finset ι)
    (hh : ∀ v ∈ s, T ≤ (hit v).card) :
    ∃ r : V → Finset ι, (∀ v, r v ⊆ hit v) ∧ (∀ v ∈ s, (r v).card = T) := by
  have h (v : V) : ∃ a : Finset ι, a ⊆ hit v ∧ (v ∈ s → a.card = T) := by
    by_cases hv : v ∈ s
    · obtain ⟨a,ha,hc⟩ := exists_subset_card_eq (hh v hv)
      exact ⟨a,ha,fun _ => hc⟩
    · exact ⟨∅,empty_subset _,fun he => (hv he).elim⟩
  obtain ⟨r,hr⟩ := Classical.axiomOfChoice h
  exact ⟨r,fun v => (hr v).1,fun v => (hr v).2⟩

variable [Fintype ι]

theorem count (a : Finset ι) : (∑ i, if i ∈ a then 1 else 0 : ℕ) = a.card := by
  rw [← sum_filter]
  simp

theorem count_pair (a b : Finset ι) :
    (∑ i, (if i ∈ a then 1 else 0) * (if i ∈ b then 1 else 0) : ℕ) = (a ∩ b).card := by
  rw [← count]
  refine sum_congr rfl fun i _ => ?_
  by_cases ha : i ∈ a <;> simp [ha]

theorem first (s : Finset V) (hit : V → Finset ι) (hh : ∀ v ∈ s, (hit v).card = T) :
    ∑ i, weight s hit i = s.card * T := by
  unfold weight
  rw [sum_comm]
  simp only [count]
  rw [sum_congr rfl hh,sum_const,nsmul_eq_mul,Nat.cast_id]

theorem second (s : Finset V) (hit : V → Finset ι) :
    ∑ i, weight s hit i ^ 2 = ∑ v ∈ s, ∑ w ∈ s, (hit v ∩ hit w).card := by
  simp only [weight,pow_two,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [count_pair,inter_comm]

theorem second_le (s : Finset V) (hit : V → Finset ι)
    (hh : ∀ v ∈ s, (hit v).card = T)
    (hp : ∀ v ∈ s, ∀ w ∈ s, v ≠ w → (hit v ∩ hit w).card ≤ Z) (ht : Z < T) :
    ∑ i, weight s hit i ^ 2 ≤ s.card * (s.card * Z + (T-Z)) := by
  have hc (a : ℕ) : (∑ _v ∈ s, a) = s.card * a := by simp
  rw [second,← hc]
  refine sum_le_sum fun v hv => ?_
  calc
    _ ≤ ∑ w ∈ s, (Z + if v = w then T-Z else 0) := by
      refine sum_le_sum fun w hw => ?_
      by_cases he : v = w
      · subst w
        rw [inter_self,hh v hv,ite_eq_left rfl,Nat.add_sub_of_le ht.le]
      · rw [ite_eq_right he,add_zero]
        exact hp v hv w hw he
    _ = _ := by simp [sum_add_distrib,hv]

theorem moments (s : Finset V) (hit : V → Finset ι)
    (hh : ∀ v ∈ s, (hit v).card = T)
    (hp : ∀ v ∈ s, ∀ w ∈ s, v ≠ w → (hit v ∩ hit w).card ≤ Z) (ht : Z < T) :
    (s.card*T)^2 ≤ Fintype.card ι * (s.card * (s.card * Z + (T-Z))) := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => 1) (weight s hit)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,mul_one,first s hit hh] at h
  exact h.trans (Nat.mul_le_mul_left _ (second_le s hit hh hp ht))

theorem incompatible (cut : n*(T-Z) < L*(T^2-n*Z)) :
    n * (L * (L * Z + (T-Z))) < (L*T)^2 := by
  have hL : 0 < L := Nat.pos_of_ne_zero fun h => by
    rw [h,zero_mul] at cut
    exact Nat.not_lt_zero _ cut
  have hZ : n*Z ≤ T^2 := le_of_not_gt fun h => by
    rw [Nat.sub_eq_zero_of_le h.le,mul_zero] at cut
    exact Nat.not_lt_zero _ cut
  have add := Nat.add_lt_add_right cut (L*(n*Z))
  rw [← mul_add,Nat.sub_add_cancel hZ] at add
  calc
    _ = L * (n*(T-Z) + L*(n*Z)) := by ring
    _ < L * (L*T^2) := Nat.mul_lt_mul_of_pos_left add hL
    _ = _ := by ring

/-- Strict list bound using a pairwise agreement cap. No scalar
projection or independence assumption is needed for this inequality. -/
theorem johnson (s : Finset V) (hit : V → Finset ι) (hn : Fintype.card ι = n)
    (hh : ∀ v ∈ s, T ≤ (hit v).card)
    (hp : ∀ v ∈ s, ∀ w ∈ s, v ≠ w → (hit v ∩ hit w).card ≤ Z)
    (ht : Z < T) (cut : n*(T-Z) < L*(T^2-n*Z)) : s.card < L := by
  obtain ⟨r,hr,hc⟩ := trim s hit hh
  have pair (v : V) (hv : v ∈ s) (w : V) (hw : w ∈ s) (hne : v ≠ w) :
      (r v ∩ r w).card ≤ Z := by
    refine le_trans (card_le_card ?_) (hp v hv w hw hne)
    intro i hi
    obtain ⟨ha,hb⟩ := mem_inter.mp hi
    exact mem_inter.mpr ⟨hr v ha,hr w hb⟩
  have h := moments s r hc pair ht
  rw [hn] at h
  exact lt_of_not_ge fun hL =>
    (incompatible (cut.trans_le (Nat.mul_le_mul_right _ hL))).not_ge h

end CST2.CodeJohnson
#print axioms CST2.CodeJohnson.trim
#print axioms CST2.CodeJohnson.count
#print axioms CST2.CodeJohnson.count_pair
#print axioms CST2.CodeJohnson.first
#print axioms CST2.CodeJohnson.second
#print axioms CST2.CodeJohnson.second_le
#print axioms CST2.CodeJohnson.moments
#print axioms CST2.CodeJohnson.incompatible
#print axioms CST2.CodeJohnson.johnson
