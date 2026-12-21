import FlowEmitBase
import FlowNeed

/-! A turn has exactly five receipts. Their alphabets may differ.
The selected tape projections come with the key-independent coordinate
proof and the values must match that same tape. -/
open scoped Classical
noncomputable section
namespace CST2.FlowEmitTurn
open FlowEmitBase FlowNeedBase ReverseFold DrawLaw BatchLaw ReplyModel PhaseBuildTurn
set_option maxHeartbeats 3300000
set_option maxRecDepth 8000

variable {J : Type} {S S' : Supply J}
variable {E I V W A U B : Type} [Field E] [Fintype E] [Fintype I]
    [AddCommGroup V] [Module E V] [Fintype V]
    [AddCommGroup W] [Module E W] [Fintype W]
    [AddCommGroup A] [Module E A] [Fintype A]
    [AddCommGroup U] [Module E U] [AddCommGroup B] [Module E B]
    {n m N s R T : ℕ}
    {f : Step E (Fin n) V U} {g : Step E (Fin n) W B} {j : Step E (Fin n) A E}
    {e : (Fin m → E) ≃ₗ[E] Pair E V}
    {v : Tape (Fin R → E) (Batch E I N s) E}

variable {d : Data E (Fin R → E) I N s} {T₀ : ℕ}

structure Group (S : Supply J) (f : Step E (Fin n) V U) (g : Step E (Fin n) W B)
    (j : Step E (Fin n) A E) (e : (Fin m → E) ≃ₗ[E] Pair E V)
    (v : Tape (Fin R → E) (Batch E I N s) E)
    (d : Data E (Fin R → E) I N s) (T₀ T : ℕ) where
  model : Model f g j e v T
  X : Fin 5 → Type
  finite : ∀ u, Fintype (X u)
  coord : ∀ u, Tape (Fin R → E) (Batch E I N s) E → X u
  pos : ∀ u, TapeFees.Read _ _ _ (X u) u (coord u)
  slip : ∀ u, letI := finite u; Slip S (PhaseBuildOp.test model d T₀ u (coord u))
  separate : Function.Injective (fun u => (slip u).key)
  decode : ∀ u, (slip u).value = coord u v

theorem need (p : Group S f g j e v d T₀ T) :
    FlowNeedSwitch.Need S f g j e v d T₀ T := by
  let _ := p.finite
  exact ⟨p.model,_,p.separate,p.X,p.finite,p.coord,p.pos,
    fun u => at_value (p.slip u) _ (p.decode u)⟩
end CST2.FlowEmitTurn
#print axioms CST2.FlowEmitTurn.need
