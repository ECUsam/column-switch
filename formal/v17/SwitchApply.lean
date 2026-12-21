import ProtocolCharge
import FreshLedger
import VerifiedAppendix

/-! Form a six-test block of the protocol route from an actual
Appendix A experiment. The prefix proof is generated here, including
the numerical threshold check for the chosen row. -/
open Finset Polynomial
open scoped Classical
noncomputable section
namespace CST2.SwitchApply
open DrawLaw BatchLaw FiveKeys FoldStage ReplyModel TapeFees ProtocolCharge
set_option maxHeartbeats 2800000
set_option maxRecDepth 6800

variable {E I V₁ V₂ V₃ U₁ U₂ U₃ : Type}
  [Field E] [Fintype E] [Fintype I]
  [AddCommGroup V₁] [Module E V₁] [Fintype V₁]
  [AddCommGroup V₂] [Module E V₂] [Fintype V₂]
  [AddCommGroup V₃] [Module E V₃] [Fintype V₃]
  [AddCommGroup U₁] [Module E U₁]
  [AddCommGroup U₂] [Module E U₂]
  [AddCommGroup U₃] [Module E U₃]
  {n Z T L m R N s : ℕ} [NeZero N]
  (packed : Bool) (k : ℕ)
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


variable {t : ℕ} (w : Tape (Fin R → E) (Batch E I N s) E) (slot : Fin 5 ↪ Fin t)

def block (hZT : Z < T) (hT : T ≤ n) (hR : R = 27 ∨ R = 34)
    (hL : S.card ≤ L) (hm : m = 8*k)
    (profile : (⟨packed,Fintype.card E,n,Z,T,L,R,k⟩ : CertCheck.Profile) ∈ CertCheck.profiles) :
    let q := FoldRule.charge packed (Fintype.card E) k R L
    let r₁ := FoldRule.rule packed k 1 s₁ (fun _ => e₁.toLinearMap) g₁
    let r₂ := FoldRule.rule packed k 2 s₂ (fun x => FoldMaps.second x.2 e₁ e₂) g₂
    let r₃ := FoldRule.rule packed k 3 s₃
      (fun x => FoldMaps.third x.2.1 x.2.2 e₁ e₂ e₃) g₃
    let f := FoldDraws.fold q r₁ r₂ r₃
    Block t [lock e₁ S w,sample data T₀ w,cancel data w,f 1 w,f 2 w,f 3 w] := by
  intro q r₁ r₂ r₃ f
  have h := VerifiedAppendix.appendixA true packed k s₁ s₂ s₃ e₁ e₂ e₃
    g₁ g₂ g₃ S data T₀ hZT hT hR hL hm profile
  exact .switch (FoldDraws.events q r₁ r₂ r₃) (lock e₁ S)
    (sample data T₀) (cancel data) f _ h.2.1 w slot

section Fresh
variable {J : Type} [DecidableEq J] {Y : J → Type} [∀ i, Fintype (Y i)]
  (key : J) (x : ∀ i, Y i) (event : (∀ i, Y i) → Prop)
  {u : ℕ} {read : Tape (Fin R → E) (Batch E I N s) E → Y key}
  (pos : Read (Fin R → E) (Batch E I N s) E (Y key) u read)

/- Fix every private coordinate except the new key. All openings
using it must interpret the same prefix, including pending ancestors.
They need not use the same future transcript. -/
include pos in
omit [Fintype V₁] [FiniteDimensional E V₁] in
theorem local_fee (hL : S.card ≤ L) (hR : 1 ≤ R) (price : ℚ) (hp : 0 ≤ price)
    (b : ℕ → ℚ)
    (r₁ : Batch E I N s → FoldDraws.Rule (Fin R → E) E (b 1))
    (r₂ : Batch E I N s × E → FoldDraws.Rule (Fin R → E) E (b 2))
    (r₃ : Batch E I N s × E × E → FoldDraws.Rule (Fin R → E) E (b 3))
    (hc : cap (sigma L m (Fintype.card E)) (old T₀ N s) (Fintype.card E) b u ≤ price)
    (ctx : ∀ a, event (Function.update x key a) →
      ∃ v, (hist _ _ _ u).r w v ∧ read v = a ∧
        Potential.V (hist _ _ _) (FoldDraws.events b r₁ r₂ r₃) Charges.δ u v < 1 ∧
        eventAt (FoldDraws.events b r₁ r₂ r₃) (lock e₁ S)
          (sample data T₀) (cancel data) (FoldDraws.fold b r₁ r₂ r₃) u v) :
    FreshLedger.paid event price key x := by
  refine ⟨switchFee e₁ S hL hR data T₀ b r₁ r₂ r₃ pos w,?_,?_⟩
  · simp only [switchFee]
    split
    · exact hc
    · exact hp
  intro a ha
  obtain ⟨v,hv,rfl,live,he⟩ := ctx a ha
  rw [← Adaptive.adapted _ _ u hv] at live
  exact covers_switch e₁ S hL hR data T₀ b r₁ r₂ r₃ pos w v hv live he

end Fresh
end CST2.SwitchApply
#print axioms CST2.SwitchApply.local_fee
