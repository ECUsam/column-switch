import FoldStage
import Canonical

/-! The three fits of Appendix A.3. The ambient vector spaces and frozen
tables may differ between folds. The same seed tape drives all directions
and the affine batch terms. The only input about the nonlinear direction
family is the explicit hypothesis dir. -/
open Finset
noncomputable section
namespace CST2.AppendixA3
open ReplyModel FoldStage SingleReply
set_option maxHeartbeats 2000000

def budget (strong packed : Bool) (Q n Z T L m R k i : ℕ) : ℚ :=
  p strong (decide (i=1)) Q n Z T L m R (Witness.threshold packed k i R)

variable {E B V₁ V₂ V₃ U₁ U₂ U₃ : Type}
  [Field E] [Fintype E] [Fintype B] [Nonempty B]
  [AddCommGroup V₁] [Module E V₁] [Fintype V₁]
  [AddCommGroup V₂] [Module E V₂] [Fintype V₂]
  [AddCommGroup V₃] [Module E V₃] [Fintype V₃]
  [AddCommGroup U₁] [Module E U₁]
  [AddCommGroup U₂] [Module E U₂]
  [AddCommGroup U₃] [Module E U₃]
  {n Z T L m R : ℕ}
  (strong packed : Bool) (k : ℕ)
  (s₁ : Table E V₁ U₁ B n Z T L R)
  (s₂ : Table E V₂ U₂ (B × E) n Z T L R)
  (s₃ : Table E V₃ U₃ (B × E × E) n Z T L R)
  (e₁ : (Fin m → E) ≃ₗ[E] Pair E V₁)
  (e₂ : (V₁ →ₗ[E] E) ≃ₗ[E] Pair E V₂)
  (e₃ : (V₂ →ₗ[E] E) ≃ₗ[E] Pair E V₃)

def events : ℕ → Canonical.Law (Fin R → E) B E → Prop :=
  Canonical.events
    (seeds s₁ true (Witness.threshold packed k 1 R) (fun _ => e₁.toLinearMap))
    (seeds s₂ false (Witness.threshold packed k 2 R)
      (fun x => FoldMaps.second x.2 e₁ e₂))
    (seeds s₃ false (Witness.threshold packed k 3 R)
      (fun x => FoldMaps.third x.2.1 x.2.2 e₁ e₂ e₃))

variable [FiniteDimensional E V₁] [FiniteDimensional E V₂] [FiniteDimensional E V₃]

/-- No fixed reply or independence between the three fitting events is
assumed. Endpoints from a previous fold make a later fit inactive. -/
theorem appendixA3 (hZT : Z < T) (hT : T ≤ n) (hR : R = 27 ∨ R = 34)
    (dir : Eliminate.Direction E m R) :
    ∀ i ∈ ({1,2,3} : Finset ℕ),
      Adaptive.prob (events packed k s₁ s₂ s₃ e₁ e₂ e₃ i) ≤
        budget strong packed (Fintype.card E) n Z T L m R k i := by
  unfold events
  refine Canonical.entry (budget strong packed (Fintype.card E) n Z T L m R k)
    _ _ _ ?_ ?_ ?_ ?_
  · intro x
    exact mass s₁ strong true _ (fun _ => e₁.toLinearMap) hZT hT dir
      (scheduled packed k 1 R (by simp) hR) x e₁.surjective
  · intro x hx
    exact mass s₂ strong false _ (fun t => FoldMaps.second t.2 e₁ e₂) hZT hT dir
      (scheduled packed k 2 R (by simp) hR) x
      (FoldMaps.second_surjective e₁ e₂ hx.1 hx.2)
  · intro x hx
    exact mass s₃ strong false _ (fun t => FoldMaps.third t.2.1 t.2.2 e₁ e₂ e₃) hZT hT dir
      (scheduled packed k 3 R (by simp) hR) x
      (FoldMaps.third_surjective x.2.2 e₁ e₂ e₃ hx.1.1 hx.1.2)
  · intro i _
    exact p_nonneg _ _ _ _ _ _ _ _ _ _ hZT hT

/-- Compose the actual events with A.4. The remaining numerical condition
is on the displayed witness sums, not on unknown event probabilities. -/
theorem to_prefix (hZT : Z < T) (hT : T ≤ n) (hR : R = 27 ∨ R = 34)
    (dir : Eliminate.Direction E m R)
    (hc : PrefixBudget.initialCost (budget strong packed (Fintype.card E) n Z T L m R k) < 1) :
    Adaptive.PrefixBounds (Canonical.hist (Fin R → E) B E)
      (events packed k s₁ s₂ s₃ e₁ e₂ e₃)
      (budget strong packed (Fintype.card E) n Z T L m R k) := by
  refine Adaptive.from_entry _ _ _ rfl ?_ (Canonical.measurable _ _ _)
    (appendixA3 strong packed k s₁ s₂ s₃ e₁ e₂ e₃ hZT hT hR dir) hc
  unfold Canonical.hist
  exact Prefix.refinements _ _ _ _

end CST2.AppendixA3
#print axioms CST2.AppendixA3.appendixA3
#print axioms CST2.AppendixA3.to_prefix
