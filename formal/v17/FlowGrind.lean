import GateTiming
import Mathlib.Algebra.BigOperators.Fin

/-! Count all work queries in the adaptive machine, including
repetitions. A first-use work slot consumes one such query. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.FlowGrind
open FreshOrder GatePath
set_option maxHeartbeats 1300000
set_option maxRecDepth 7800

variable {J P H : Type} [DecidableEq J] {Y : J → Type}
    (M : Machine Y H) (s : H) (D : Codec P Y) (x : ∀ j, Y j)

def calls (M : Machine Y H) (s : H) (D : Codec P Y) (x : ∀ j, Y j) : ℕ → ℕ
  | 0 => 0
  | n+1 =>
    match M.pick s with
    | none => 0
    | some k => (if ∃ d u, D.decode k = .work d u then 1 else 0) +
        calls M (M.step s k (x k)) D x n

def charge (i : ℕ) : ℕ :=
  match M.pick (GateOrder.state M x i s) with
  | none => 0
  | some k => if ∃ d u, D.decode k = .work d u then 1 else 0

omit [DecidableEq J] in
theorem total (n : ℕ) : calls M s D x n = ∑ i ∈ range n, charge M s D x i := by
  induction n generalizing s with
  | zero => simp [calls]
  | succ n ih =>
    rw [calls,sum_range_succ']
    cases h : M.pick s with
    | none => simp [charge,GateOrder.state,h]
    | some k =>
      simp [ih,charge,GateOrder.state,h,Nat.add_comm]

theorem charged (n : ℕ) (i : Fin n) (hi : i ∈ (GateTiming.run M s D n x).work) :
    charge M s D x i.val = 1 := by
  obtain ⟨d,u,hw⟩ := (mem_filter.mp hi).2
  have pick := ((at_work M s x D i.val d u).mp hw).1
  rw [charge,pick]
  exact ite_eq_left ⟨d,u,(D.work_iff _ d u).mpr rfl⟩

theorem bound (n : ℕ) :
    (GateTiming.run M s D n x).work.card ≤ calls M s D x n := by
  rw [total,← Fin.sum_univ_eq_sum_range]
  let W := (GateTiming.run M s D n x).work
  calc
    W.card = ∑ _i ∈ W, (1 : ℕ) := by simp
    _ = ∑ i ∈ W, charge M s D x i.val :=
      sum_congr rfl (fun i hi => (charged M s D x n i hi).symm)
    _ ≤ _ := sum_le_sum_of_subset (subset_univ W)

end CST2.FlowGrind
#print axioms CST2.FlowGrind.total
#print axioms CST2.FlowGrind.charged
#print axioms CST2.FlowGrind.bound
