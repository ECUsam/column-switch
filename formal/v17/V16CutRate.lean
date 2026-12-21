import HybridLocalSetup
import Mathlib.Tactic.Positivity

/-! A prefix budget for the interspersed index and accepted-limb draws.
An index consumes one word, an accepted word consumes one still-needed
limb, and a rejection only consumes time. Pascal's rule pays the two
branches without a distributional assumption on future requests. -/
namespace CST2.V16CutRate

def cap (n d l : ℕ) : ℚ := (((n-d).choose (n+1-d-l)) : ℚ)/16^(n+1-d-l)

theorem nonneg (n d l : ℕ) : 0 ≤ cap n d l := by
  unfold cap
  positivity

theorem short {n d l : ℕ} (h : n < d+l) : cap n d l = 1 := by
  unfold cap
  rw [show n+1-d-l = 0 by omega,Nat.choose_zero_right,Nat.cast_one,pow_zero,div_one]

theorem index (n d l : ℕ) : cap (n+1) (d+1) l = cap n d l := by
  unfold cap
  rw [show n+1-(d+1) = n-d by omega,show n+1+1-(d+1) = n+1-d by omega]

theorem step {n d l : ℕ} (h : d+l ≤ n) :
    cap n d l + (1/16)*cap n d (l+1) = cap (n+1) d (l+1) := by
  unfold cap
  rw [show n+1+1-d-(l+1) = n-d-l+1 by omega,
    show n+1-d-(l+1) = n-d-l by omega,
    show n+1-d-l = n-d-l+1 by omega,
    show n+1-d = n-d+1 by omega,
    Nat.choose_succ_succ,Nat.cast_add,add_div,pow_succ,div_mul_div_comm,one_mul,
    mul_comm (16:ℚ)]
  exact add_comm _ _

theorem fee {d : ℕ} (hd : d ≤ 126) : cap 126 d (2*d) = HybridLocalSetup.fee d := by
  unfold cap HybridLocalSetup.fee HybridLocalSetup.rejects HybridLocalSetup.tries
  rw [show HybridLocalSetup.words = 126 by decide,show 126+1-d = 126-d+1 by omega]

end CST2.V16CutRate
