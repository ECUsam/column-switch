import FiveKeys
import EntryClosed
import FoldRule

/-! Appendix A, finite uniform experiment at a frozen table.
One tape independent of the entry data supplies the direction, the old
leaf sample and batch randomness, and all three challenges. Each reply
is a function of exactly the draws that precede its own challenge.
Neither a direction estimate nor any local probability is an input. -/
open Finset Polynomial
open scoped Classical
noncomputable section
namespace CST2.AppendixA
open DrawLaw BatchLaw FiveKeys FoldStage ReplyModel
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {E I V₁ V₂ V₃ U₁ U₂ U₃ : Type}
  [Field E] [Fintype E] [Fintype I]
  [AddCommGroup V₁] [Module E V₁] [Fintype V₁]
  [AddCommGroup V₂] [Module E V₂] [Fintype V₂]
  [AddCommGroup V₃] [Module E V₃] [Fintype V₃]
  [AddCommGroup U₁] [Module E U₁]
  [AddCommGroup U₂] [Module E U₂]
  [AddCommGroup U₃] [Module E U₃]
  {n Z T L m R N s : ℕ} [NeZero N]
  (strong packed : Bool) (k : ℕ)
  (s₁ : Table E V₁ U₁ (Batch E I N s) n Z T L R)
  (s₂ : Table E V₂ U₂ (Batch E I N s × E) n Z T L R)
  (s₃ : Table E V₃ U₃ (Batch E I N s × E × E) n Z T L R)
  (e₁ : (Fin m → E) ≃ₗ[E] Pair E V₁)
  (e₂ : (V₁ →ₗ[E] E) ≃ₗ[E] Pair E V₂)
  (e₃ : (V₂ →ₗ[E] E) ≃ₗ[E] Pair E V₃)
  [FiniteDimensional E V₁] [FiniteDimensional E V₂] [FiniteDimensional E V₃]
  (g₁ : Batch E I N s → (Fin R → E) → E[X])
  (g₂ : Batch E I N s × E → (Fin R → E) → E[X])
  (g₃ : Batch E I N s × E × E → (Fin R → E) → E[X])
  (S : Finset (V₁ × V₁)) (data : Data E (Fin R → E) I N s) (T₀ : ℕ)

/-- The general theorem separates a numerical condition from the abstract
code and sampling data. A finite certificate can discharge the condition. -/
theorem closed (hZT : Z < T) (hT : T ≤ n) (hR : R = 27 ∨ R = 34) (hL : S.card ≤ L)
    (hc : PrefixBudget.initialCost
      (SharpEntry.budget strong packed (Fintype.card E) n Z T L m R k) < 1) :
    let q := FoldRule.charge packed (Fintype.card E) k R L
    let r₁ := FoldRule.rule packed k 1 s₁ (fun _ => e₁.toLinearMap) g₁
    let r₂ := FoldRule.rule packed k 2 s₂ (fun x => FoldMaps.second x.2 e₁ e₂) g₂
    let r₃ := FoldRule.rule packed k 3 s₃
      (fun x => FoldMaps.third x.2.1 x.2.2 e₁ e₂ e₃) g₃
    let h := hist (Fin R → E) (Batch E I N s) E
    let A := FoldDraws.events q r₁ r₂ r₃
    let p := SharpEntry.budget strong packed (Fintype.card E) n Z T L m R k
    (∀ i ∈ ({1,2,3} : Finset ℕ), Adaptive.prob (A i) ≤ p i) ∧
      Adaptive.PrefixBounds h A p ∧
      Charges.Five h A (lock e₁ S) (sample data T₀) (cancel data)
        (FoldDraws.fold q r₁ r₂ r₃) (sigma L m (Fintype.card E)) (old T₀ N s)
        (Fintype.card E) q := by
  intro q r₁ r₂ r₃ h A p
  have entry : ∀ i ∈ ({1,2,3} : Finset ℕ), Adaptive.prob (A i) ≤ p i := by
    exact EntryClosed.on_tape strong packed k s₁ s₂ s₃ e₁ e₂ e₃ hZT hT hR
  refine ⟨entry,Adaptive.from_entry h A p rfl ?_
    (FoldDraws.measurable q r₁ r₂ r₃) entry hc,
    FiveKeys.five e₁ S hL (by omega) data T₀ q r₁ r₂ r₃⟩
  unfold h hist
  exact Prefix.refinements _ _ _ _

end CST2.AppendixA
#print axioms CST2.AppendixA.closed
