import CertSound

/-!
Appendix D.3 uses two rows not present in the earlier tail table.
Certify all twelve field, switch and fold combinations using the original
integer sieve. The comparison lemma then covers both the original and the
sharpened versions of the sieve. We only need the strict budget below one.
-/
namespace CST2.HybridLocalSwitch
open CertCheck
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

def checkedRow (p n Z T L k : ℕ) : Bool :=
  [1,2,3].all (fun i => valid true (p^6) n Z T L 34 k i)

theorem rows (p : ℕ) (hp : p = 2013265921 ∨ p = 2130706433) :
    checkedRow p 32768 2283 4608 2426 2048 = true ∧
    checkedRow p 8192 293 640 3754 256 = true := by
  rcases hp with rfl | rfl <;> decide +kernel

theorem initial (strong : Bool) {p n Z T L k : ℕ}
    (hp : 0 < p) (hzt : Z < T) (ht : T ≤ n) (hc : checkedRow p n Z T L k = true) :
    PrefixBudget.initialCost (SharpEntry.budget strong true (p^6) n Z T L (8*k) 34 k) < 1 := by
  apply CertBudget.total
  intro i hi
  have hi' : i ∈ ([1,2,3] : List ℕ) := by simpa using hi
  exact CertSound.valid_fold strong true (p^6) n Z T L 34 k i
    (pow_pos hp _) hzt ht hi (Or.inr rfl) (List.all_eq_true.mp hc i hi')

/-- Both entry conditions for the 34-seed packed switches, at the two
actual message lengths. This is independent of the head schedule. -/
theorem both (strong : Bool) (p : ℕ) (hp : p = 2013265921 ∨ p = 2130706433) :
    PrefixBudget.initialCost
      (SharpEntry.budget strong true (p^6) 32768 2283 4608 2426 16384 34 2048) < 1 ∧
    PrefixBudget.initialCost
      (SharpEntry.budget strong true (p^6) 8192 293 640 3754 2048 34 256) < 1 := by
  have h : 0 < p := by rcases hp with rfl | rfl <;> decide
  have hc := rows p hp
  exact ⟨initial strong h (by decide) (by decide) hc.1,
    initial strong h (by decide) (by decide) hc.2⟩

end CST2.HybridLocalSwitch
#print axioms CST2.HybridLocalSwitch.rows
#print axioms CST2.HybridLocalSwitch.initial
#print axioms CST2.HybridLocalSwitch.both
