import SharpFit
import AppendixA3

/-! A.3 and its adaptive prefix consequence with F_t = (m+1)^t / Q^t.
The frozen tables, schedules, fitting events and rank cutoffs are exactly
those of AppendixA3. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.SharpEntry
open ReplyModel ActualPoints SingleReply FoldStage
set_option maxHeartbeats 2000000

section
variable {E V U I : Type} [Field E] [AddCommGroup V] [Module E V]
  [AddCommGroup U] [Module E U] [Fintype E] [Fintype I] [Fintype V]
  {Z T L R m : ℕ} {S : ℕ → ℕ}
  {D : I → V →ₗ[E] U} {present : Finset I}
theorem slice [FiniteDimensional E V] (strong first : Bool) (F₀ F₁ : I → U)
    (hZT : Z < T) (hT : T ≤ Fintype.card I) (hdist : RankFilter.Dist D Z)
    (hl : ListBound D present T L) (dir : SharpFit.StrongDirection E m R)
    (hs : Witness.Schedule S (R + free first))
    (G : (Fin m → E) →ₗ[E] Pair E V) (hd : Function.Surjective G)
    (a₀ : Pack E V) (A : (Fin R → E) →ₗ[E] Pack E V) :
    ((ReplyEvent.bad D F₀ F₁ present T first G a₀ A (S (R+free first))).card : ℚ) ≤
      SharpFit.p strong first (Fintype.card E) (Fintype.card I) Z T L m R S *
        Fintype.card (Fin R → E) := by
  exact le_trans (Nat.cast_le.mpr (card_le_card ReplyEvent.include_event))
    (SharpFit.normalized strong first (data F₀ F₁ hZT hT hdist hl) dir hs G hd _ _)
end

section
variable {E V U C : Type} [Field E] [AddCommGroup V] [Module E V]
  [AddCommGroup U] [Module E U] [Fintype V] [Fintype E]
  {n Z T L m R : ℕ}

theorem mass [FiniteDimensional E V] (s : Table E V U C n Z T L R)
    (strong first : Bool) (S : ℕ → ℕ) (G : C → (Fin m → E) →ₗ[E] Pair E V)
    (hZT : Z < T) (hT : T ≤ n) (dir : SharpFit.StrongDirection E m R)
    (hs : Witness.Schedule S (R + free first)) (x : C) (hd : Function.Surjective (G x)) :
    ((seeds s first S G x).card : ℚ) ≤
      SharpFit.p strong first (Fintype.card E) n Z T L m R S * Fintype.card (Fin R → E) := by
  have ht : T ≤ Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using hT
  simpa only [Fintype.card_fin, seeds] using
    slice strong first (s.F₀ x) (s.F₁ x) hZT ht s.dist (diagonal (s.lists x))
      dir hs (G x) hd (s.a₀ x) (s.A x)
end

theorem estimate_nonneg (strong first : Bool) (Q n Z T L m R : ℕ) (S : ℕ → ℕ)
    (hZT : Z < T) (hT : T ≤ n) : 0 ≤ SharpFit.p strong first Q n Z T L m R S := by
  have hc : 0 ≤ Retain.rate n Z T := zero_le_one.trans (Retain.rate_one_le hZT hT)
  unfold SharpFit.p
  refine Finset.sum_nonneg fun j _ =>
    div_nonneg (mul_nonneg ?_ (SharpFit.cost_nonneg ..)) (Nat.cast_nonneg _)
  unfold Witness.count
  split
  · refine Finset.sum_nonneg fun d _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)) ?_
    exact pow_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (pow_nonneg hc _)) _
  · exact pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _

def budget (strong packed : Bool) (Q n Z T L m R k i : ℕ) : ℚ :=
  SharpFit.p strong (decide (i=1)) Q n Z T L m R (Witness.threshold packed k i R)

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

variable [FiniteDimensional E V₁] [FiniteDimensional E V₂] [FiniteDimensional E V₃]

/-- No fixed reply or independence between the three fitting events is
assumed. Endpoints from a previous fold make a later fit inactive. -/
theorem entry (hZT : Z < T) (hT : T ≤ n) (hR : R = 27 ∨ R = 34)
    (dir : SharpFit.StrongDirection E m R) :
    ∀ i ∈ ({1,2,3} : Finset ℕ),
      Adaptive.prob (AppendixA3.events packed k s₁ s₂ s₃ e₁ e₂ e₃ i) ≤
        budget strong packed (Fintype.card E) n Z T L m R k i := by
  unfold AppendixA3.events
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
    exact estimate_nonneg _ _ _ _ _ _ _ _ _ _ hZT hT

/-- Compose the actual events with A.4. The remaining numerical condition
is on the displayed witness sums, not on unknown event probabilities. -/
theorem to_prefix (hZT : Z < T) (hT : T ≤ n) (hR : R = 27 ∨ R = 34)
    (dir : SharpFit.StrongDirection E m R)
    (hc : PrefixBudget.initialCost (budget strong packed (Fintype.card E) n Z T L m R k) < 1) :
    Adaptive.PrefixBounds (Canonical.hist (Fin R → E) B E)
      (AppendixA3.events packed k s₁ s₂ s₃ e₁ e₂ e₃)
      (budget strong packed (Fintype.card E) n Z T L m R k) := by
  refine Adaptive.from_entry _ _ _ rfl ?_ (Canonical.measurable _ _ _)
    (entry strong packed k s₁ s₂ s₃ e₁ e₂ e₃ hZT hT hR dir) hc
  unfold Canonical.hist
  exact Prefix.refinements _ _ _ _

end CST2.SharpEntry
#print axioms CST2.SharpEntry.slice
#print axioms CST2.SharpEntry.mass
#print axioms CST2.SharpEntry.estimate_nonneg
#print axioms CST2.SharpEntry.entry
#print axioms CST2.SharpEntry.to_prefix
