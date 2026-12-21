import RankCutoff

/-! The integer feasibility test covers either choice of rank sieve.
The denominator has a list presentation for direct computation. -/
open Finset
namespace CST2.CertSieve

theorem eligible {strong : Bool} {n Z T j d : ℕ} {S : ℕ → ℕ}
    (hzt : Z < T) (ht : T ≤ n)
    (hd : d ∈ Witness.ranks strong n (Retain.rate n Z T) S j) :
    S j * (T-Z)^(j-d-1) ≤ (n+1)*d*(n-Z)^(j-d-1) := by
  have hh : d ∈ Witness.ranks false n (Retain.rate n Z T) S j := by
    cases strong
    · exact hd
    · exact RankCutoff.subset hzt ht S j hd
  have he := (mem_filter.mp hh).2
  change (S j : ℚ) ≤ ((n : ℚ)+1)*d * Retain.rate n Z T ^ (j-d-1) at he
  rw [Retain.rate, ← Nat.cast_sub (hzt.le.trans ht), ← Nat.cast_sub hzt.le, div_pow,
    ← mul_div_assoc] at he
  have hp : (0 : ℚ) < ((T-Z : ℕ) : ℚ)^(j-d-1) :=
    pow_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hzt)) _
  exact_mod_cast (le_div_iff₀ hp).mp he

theorem denom_eq (S : ℕ → ℕ) (j : ℕ) :
    ((List.range j).map (fun v => S j - S v)).prod = WitnessMass.denom S j := by
  have h : (List.range j).toFinset = range j := by ext v; simp
  rw [← List.prod_toFinset _ List.nodup_range, h]
  rfl

end CST2.CertSieve
#print axioms CST2.CertSieve.eligible
#print axioms CST2.CertSieve.denom_eq
