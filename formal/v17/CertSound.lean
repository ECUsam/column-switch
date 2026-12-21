import CertCheck
import CertBudget
import CertSieve
import CertSum

/-! Soundness of the small integer checker. Only the original rank sieve
is used for the enumeration, hence each row certifies both versions. -/
open Finset
namespace CST2.CertSound
open CertCheck
set_option maxHeartbeats 1800000

theorem valid_fold (strong packed : Bool) (Q n Z T L R k i : ℕ)
    (hq : 0 < Q) (hzt : Z < T) (ht : T ≤ n)
    (hi : i ∈ ({1,2,3} : Finset ℕ)) (hR : R = 27 ∨ R = 34)
    (hv : valid packed Q n Z T L R k i = true) :
    SharpEntry.budget strong packed Q n Z T L (8*k) R k i *
      ((2:ℚ)^(129*(i+1))) ≤ 15/8 := by
  let S := Witness.threshold packed k i R
  let a := SingleReply.free (decide (i=1))
  let J := R+a
  have ha : (if i=1 then 4 else 3) = a := by simp [a,SingleReply.free]
  simp only [valid,ha,Bool.and_eq_true,decide_eq_true_eq] at hv
  have hp : ∀ j ≤ J, 0 < WitnessMass.denom S j := fun _ hj =>
    WitnessMass.denom_pos (SingleReply.scheduled packed k i R hi hR).inc hj
  have he (j : ℕ) : denom S j = WitnessMass.denom S j := CertSieve.denom_eq S j
  apply CertSum.fold_bound strong packed Q n Z T L (8*k) R k i hi hR
  · intro _ _ _ j hj hlt d hd
    have hd' := mem_Icc.mp (mem_filter.mp hd).1
    have hel : eligible n Z T (S j) j d = true :=
      decide_eq_true (CertSieve.eligible hzt ht hd)
    have h1 := List.all_eq_true.mp hv.2 j (List.mem_range.mpr hlt)
    have h2 := List.all_eq_true.mp h1 d (List.mem_range.mpr (Nat.lt_succ_of_le hd'.2))
    change (if 2 ≤ d ∧ eligible n Z T (S j) j d = true then
        decide (CertTerm.term Q n Z T L (8*k) a i j d (denom S j)) else true) = true at h2
    rw [ite_eq_left ⟨hd'.1,hel⟩, he] at h2
    exact CertTerm.term_le hq hzt ht hd'.2 (hp j (mem_Icc.mp hj).2) (of_decide_eq_true h2)
  · intro _ _ _
    have hl : CertTerm.last Q L (8*k) a i J (denom S J) := hv.1
    rw [he] at hl
    exact CertTerm.last_le hq (hp J le_rfl) hl

/-- Numerical condition for each concrete field and tail tuple.
The input membership is the exact profile, including the field cardinality. -/
theorem initial (strong packed : Bool) (Q n Z T L R k : ℕ)
    (hq : 0 < Q) (hzt : Z < T) (ht : T ≤ n) (hR : R = 27 ∨ R = 34)
    (h : (⟨packed,Q,n,Z,T,L,R,k⟩ : Profile) ∈ profiles) :
    PrefixBudget.initialCost (SharpEntry.budget strong packed Q n Z T L (8*k) R k) < 1 := by
  apply CertBudget.total
  intro i hi
  have hl : i ∈ ([1,2,3] : List ℕ) := by simpa using hi
  exact valid_fold strong packed Q n Z T L R k i hq hzt ht hi hR
    (List.all_eq_true.mp (List.all_eq_true.mp checked _ h) i hl)

end CST2.CertSound
#print axioms CST2.CertSound.valid_fold
#print axioms CST2.CertSound.initial
