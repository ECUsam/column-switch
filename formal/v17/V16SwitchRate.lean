import HybridLocal
import HybridLocalSwitch
import TapeFees
import FoldRule
import Mathlib.Tactic.FinCases

/-! The two measured Hybrid switches, with one gate at the batch key.
Check each local estimate against the exact entries in Appendix D.3. -/
namespace CST2.V16Switch
open HybridLocal
open WorkNumbers (Stage sampling pairsQ_eq)
set_option maxHeartbeats 5500000
set_option maxRecDepth 12000

inductive Row : Stage → Stage → ℕ → Prop where
  | first : Row (HybridLocal.first .hybrid) middle 2283
  | second : Row middle last 293

def eta (p : ℕ) (o : Stage) : ℚ := sampling o + 28 / Q p + 16 / WorkBudget.K

def price (p : ℕ) (o : Stage) (u : Fin 5) : ℚ :=
  if u.val = 1 then eta p o else beta p .hybrid

def amount (p : ℕ) (o a : Stage) (u : Fin 5) : ℚ :=
  TapeFees.cap (WorkNumbers.pairsQ a.L * ((o.k+1:ℕ):ℚ) / (p^6:ℕ))
    (FiveKeys.old o.T o.n o.s) ((p^6:ℕ):ℚ)
    (FoldRule.charge true (p^6) a.k 34 a.L) u

variable {p Z : ℕ} {o a : Stage}

theorem gates (r : Row o a Z) (p : ℕ) :
    (eta p o, o.g) ∈ etas p .hybrid := by
  cases r
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self

theorem cap_rows (r : Row o a Z) (hp : p = 2013265921 ∨ p = 2130706433) :
    amount p o a 0 ∈ fees p a ∧ amount p o a 1 = eta p o ∧
    amount p o a 2 ∈ fees p a ∧ amount p o a 3 ∈ fees p a ∧
    amount p o a 4 ∈ fees p a := by
  cases r <;> rcases hp with rfl|rfl <;> decide +kernel

theorem paid (r : Row o a Z) (hp : p = 2013265921 ∨ p = 2130706433)
    (u : Fin 5) : amount p o a u ≤ price p o u := by
  have sub : ∀ v ∈ fees p a, v ≤ beta p .hybrid := by
    intro v hv
    apply HybridLocal.key
    cases r
    · exact List.mem_append_left _ (List.mem_append_right _ hv)
    · exact List.mem_append_right _ hv
  obtain ⟨x,y,z,b,c⟩ := cap_rows r hp
  fin_cases u
  · exact sub _ x
  · exact y.le
  · exact sub _ z
  · exact sub _ b
  · exact sub _ c

theorem original {m N s q : ℕ} (hm : m = o.k) (hn : N = o.n)
    (hs : s = o.s) (hq : q = p^6) (u : Fin 5) :
    TapeFees.cap (FiveKeys.sigma a.L m q) (FiveKeys.old o.T N s) q
      (FoldRule.charge true q a.k 34 a.L) u = amount p o a u := by
  simp only [FiveKeys.sigma,hm,hq,hn,hs,amount,pairsQ_eq]

theorem init (r : Row o a Z) (hp : p = 2013265921 ∨ p = 2130706433) :
    PrefixBudget.initialCost
      (SharpEntry.budget true true (p^6) a.n Z a.T a.L o.k 34 a.k) < 1 := by
  have h := HybridLocalSwitch.both true p hp
  cases r
  · exact h.1
  · exact h.2

end CST2.V16Switch
#print axioms CST2.V16Switch.cap_rows
#print axioms CST2.V16Switch.paid
#print axioms CST2.V16Switch.init
