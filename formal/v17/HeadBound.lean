import Adaptive
import Profiles

/-! Connect the exact integer budgets to the event over real declarations.
No finite-field construction and no scalar list certificate is assumed by
the numeric checker itself. Both are explicit hypotheses of the application. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.Head
open Tensor Coordinates CST2.Bind
set_option maxHeartbeats 1200000

theorem apply_ratio {den num bad total : ℕ} (hd : 0 < den)
    (hn : 1000*2^128*num < 652*den) (h : den*bad ≤ num*total) :
    1000*2^128*bad ≤ 652*total := by
  apply Nat.le_of_mul_le_mul_left _ hd
  calc
    _ = 1000*2^128*(den*bad) := by ac_rfl
    _ ≤ 1000*2^128*(num*total) := Nat.mul_le_mul_left _ h
    _ = 1000*2^128*num*total := by ac_rfl
    _ ≤ 652*den*total := Nat.mul_le_mul_right _ hn.le
    _ = _ := by ac_rfl

variable {F K N C : Type} [Field F] [Field K] [Algebra F K]
  [Fintype F] [Fintype K] [Fintype N] [Fintype C] {a b n m T L : ℕ}
  {D : N → Word Bool b → F}

/-- An instantiation of Fits proves both existence and a two-stage
failure probability of at most (652 / 1000) · 2⁻¹²⁸ for one experiment. -/
theorem certified_head (hL : ListBound F D T L) (hq : L < Fintype.card F)
    (hN : Fintype.card N ≤ n) (hn : n - T < Fintype.card F) (hm : n < m)
    (hk : Fintype.card K = Fintype.card F ^ 3) (Y : N → Word Bool a → F)
    (cert : Profiles.Fits (Fintype.card F) (Fintype.card K) n T L a b m)
    (q₀ : Word K a × Word K b → Claim F K a b)
    (claims : Word K a × Word K b → C → Claim F K a b)
    (star : Word K a × Word K b → C)
    (val : Word K a × Word K b → Word Bool a → K)
    (ha : ∀ z, claims z (star z) = query F (chi b z.2) (val z)) :
    (∃ z, Valid K D Y T m z) ∧
    1000*2^128 * (jointBad (Valid K D Y T m)
      (fun z => sampleFailures D Y T (q₀ z) (claims z))).card ≤
        652*Fintype.card ((Word K a × Word K b) × Draw K C a) :=
  ⟨exists_anchor K hL hq hN hn hm Y cert.2.1,
    apply_ratio cert.1 cert.2.2 (adaptive_anchor hL hq hN hn hm hk Y q₀ claims star val ha)⟩

end CST2.Head
#print axioms CST2.Head.apply_ratio
#print axioms CST2.Head.certified_head
