import FoldDraws
import ReplyModel
import BatchLaw
import CubicLock
import Direction

/-! The full fresh tape has five coordinates. At a fixed entry all
old-match sets depend only on the first coordinate. Batch residuals may
also depend on the sampled indices, including repeated occurrences. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.FiveKeys
open DrawLaw BatchLaw Filtration
set_option maxHeartbeats 1300000

variable {E V I : Type} [Field E] [Fintype E] [AddCommGroup V] [Module E V]
  [Fintype I] {m R n s L : ℕ}

def lock (e : (Fin m → E) ≃ₗ[E] ReplyModel.Pair E V) (S : Finset (V × V))
    {B : Type} (w : Tape (Fin R → E) B E) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ CubicLock.key e w.1 x = CubicLock.key e w.1 y

def sigma (L m Q : ℕ) : ℚ := (L.choose 2 : ℚ) * ((m+1:ℕ):ℚ) / Q
def old (T n s : ℕ) : ℚ := (((T-1:ℕ):ℚ)/n)^s

theorem lock_le {B : Type} [Fintype B] [Nonempty B]
    (e : (Fin m → E) ≃ₗ[E] ReplyModel.Pair E V) (S : Finset (V × V))
    (hL : S.card ≤ L) (hR : 1 ≤ R) (w : Tape (Fin R → E) B E) :
    avg (hist (Fin R → E) B E 0) (ind (lock e S)) w ≤ sigma L m (Fintype.card E) :=
  (avg0 (fun z : Fin R → E =>
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ CubicLock.key e z x = CubicLock.key e z y) w).trans_le
      (CubicLock.bound e S hL hR (Direction.lemmaA2 E m R))

/-- Derive all local charges from the frozen list, the two parts of the
old-query test and the three prefix-dependent rules. No assumption about
independence of the failure events is used. -/
theorem five [NeZero n] (e : (Fin m → E) ≃ₗ[E] ReplyModel.Pair E V)
    (S : Finset (V × V)) (hL : S.card ≤ L) (hR : 1 ≤ R)
    (d : Data E (Fin R → E) I n s) (T : ℕ) (b : ℕ → ℚ)
    (r₁ : Batch E I n s → FoldDraws.Rule (Fin R → E) E (b 1))
    (r₂ : Batch E I n s × E → FoldDraws.Rule (Fin R → E) E (b 2))
    (r₃ : Batch E I n s × E × E → FoldDraws.Rule (Fin R → E) E (b 3)) :
    Charges.Five (hist (Fin R → E) (Batch E I n s) E)
      (FoldDraws.events b r₁ r₂ r₃) (lock e S) (sample d T) (cancel d)
      (FoldDraws.fold b r₁ r₂ r₃) (sigma L m (Fintype.card E)) (old T n s)
      (Fintype.card E) b := by
  refine Charges.five _ _ _ _ _ _ _ _ _ _ ?_ (FoldDraws.measurable b r₁ r₂ r₃)
    ⟨fun w _ => lock_le e S hL hR w, fun w _ => sample_le d T (NeZero.pos n) w,
      fun w _ => cancel_le d (NeZero.pos n) w,
      fun i hi w _ hw => FoldDraws.limit b r₁ r₂ r₃ i hi w hw⟩
  unfold hist
  exact Prefix.refinements _ _ _ _

end CST2.FiveKeys
#print axioms CST2.FiveKeys.lock_le
#print axioms CST2.FiveKeys.five
