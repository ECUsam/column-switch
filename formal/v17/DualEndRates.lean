import DualEnd
import EndFees
import HybridLocal

/-! Concrete nine-event terminal ledger for Hybrid. The sample test
precedes the last sample, and each quadratic test requires only the
prefix up to its own fresh challenge. No terminal cancellation fee. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.DualEndRates
open DualEnd Tensor HonestRun HonestEnd ReverseBatch TapeFees HybridLocal
set_option maxHeartbeats 3000000
set_option maxRecDepth 7500

variable {E : Type} [Field E] {a : State E (Vec E 8) 8192}
  (z : Terminal a)

/-- Defined before any of the 32 draws or batch coefficients are read. -/
def sample (a : State E (Vec E 8) 8192) (x : Vec E 8) :
    Fee (Fin 32 → Fin 8192) where
  test := ReverseEnd.miss a 640 x
  amount := WorkNumbers.sampling last
  bound := by
    refine (ReverseEnd.sampling a 640 x (s:=32) (by decide)).trans ?_
    decide +kernel

theorem gated_price (p : ℕ) (r : Profile) :
    (sample a z.x).amount * (last.g:ℚ) / WorkBudget.H ≤ alpha p r ∧
    (sample a z.x).amount ≤ xi p r := by
  apply HybridLocal.gated
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))

variable [Fintype E] {p : ℕ}

omit [Field E] in
theorem two (r : Profile) (hq : Fintype.card E = p^6) :
    2 / (Fintype.card E : ℚ) ≤ beta p r := by
  rw [hq,Nat.cast_pow]
  apply HybridLocal.key
  apply List.mem_append_left
  apply List.mem_append_left
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_self ..)))

theorem ordinary_prices (k : ℕ) (x w : Vec E k) (fs : List (Packet E))
    (r : Profile) (hq : Fintype.card E = p^6) :
    ∀ f ∈ EndFees.rounds k x w fs, f.1.amount ≤ beta p r := by
  induction k generalizing fs with
  | zero => simp [EndFees.rounds]
  | succ k ih =>
    cases fs with
    | nil => simp [EndFees.rounds]
    | cons f fs =>
      intro c hc
      rw [EndFees.rounds,List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact two r hq
      · exact ih _ _ _ _ hc

def charges := EndFees.rounds 8 z.x (updated z) z.fs

theorem match_tests (ha : arithmetic z) :
    events z = (sample a z.x).test z.d :: (charges z).map (fun f => f.1.test f.2) := by
  rw [events,EndFees.match_rounds 8 z.x (updated z) z.fs z.t (declared z) _ ha.1 ha.2]
  rfl

theorem eight (ha : arithmetic z) : (charges z).length = 8 := by
  have h := nine z ha
  rw [match_tests z ha,List.length_cons,List.length_map] at h
  exact Nat.succ.inj h

/-- Every recorded event has a local finite-sample certificate. Adaptive
use in a gate log additionally requires matching the unrevealed coordinate. -/
theorem certified (r : Profile) (hq : Fintype.card E = p^6) (ha : arithmetic z) :
    (sample a z.x).amount * (last.g:ℚ) / WorkBudget.H ≤ alpha p r ∧
    (sample a z.x).amount ≤ xi p r ∧
    (charges z).length = 8 ∧
    (∀ f ∈ charges z, f.1.amount ≤ beta p r) ∧
    events z = (sample a z.x).test z.d :: (charges z).map (fun f => f.1.test f.2) :=
  ⟨(gated_price z p r).1,(gated_price z p r).2,eight z ha,
    ordinary_prices _ _ _ _ r hq,match_tests z ha⟩

end CST2.DualEndRates
