import FlowNeedBase
import PhaseVisitSwitch

/-! The demand for one switch concerns exactly five distinct keys.
Each key is attached to a prescribed coordinate of the common tape and
a full predicate constructed from the same legal switch model. -/
open scoped Classical
noncomputable section
namespace CST2.FlowNeedSwitch
open GatePath FreshOrder WorkNumbers PhaseDesk PhaseDeskRead FlowNeedBase
open ReverseFold DrawLaw BatchLaw ReplyModel PhaseBuildTurn
set_option maxHeartbeats 3200000
set_option maxRecDepth 7200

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

def Need (S : Supply J) (f : Step E (Fin n) V U) (g : Step E (Fin n) W B)
    (j : Step E (Fin n) A E) (e : (Fin m → E) ≃ₗ[E] Pair E V)
    (v : Tape (Fin R → E) (Batch E I N s) E)
    (d : Data E (Fin R → E) I N s) (T₀ T : ℕ) : Prop :=
  ∃ h : Model f g j e v T, ∃ keys : Fin 5 → J, Function.Injective keys ∧
    ∃ X : Fin 5 → Type, ∃ finite : ∀ u, Fintype (X u),
    ∃ read : ∀ u, Tape (Fin R → E) (Batch E I N s) E → X u,
    (∀ u, TapeFees.Read _ _ _ (X u) u (read u)) ∧
    (∀ u, letI := finite u; S (keys u)
      (PhaseBuildOp.test h d T₀ u (read u)) (read u v))

variable {d : Data E (Fin R → E) I N s} {T₀ : ℕ}

theorem mono (ext : Extends S S') (h : Need S f g j e v d T₀ T) :
    Need S' f g j e v d T₀ T := by
  obtain ⟨model,keys,dist,X,finite,read,pos,visits⟩ := h
  let _ := finite
  exact ⟨model,keys,dist,X,finite,read,pos,fun u => ext (keys u) _ _ (visits u)⟩

variable {P H : Type} [DecidableEq J] {Y : J → Type} {r : Profile}
    (M : Machine Y H) (start : H) (D : Codec P Y) (deskOp : Dispatch H D r)
    (w : ∀ j, Y j) (t : ℕ)

theorem compile (h : Need S f g j e v d T₀ T)
    (realize : ∀ (k : J) {X : Type} [Fintype X] (p : X → Prop) (x : X),
      S k p x → Read M start D w deskOp t k p x) :
    PhaseVisitSwitch.Reads M start D deskOp w t f g j e v d T₀ T := by
  obtain ⟨model,keys,dist,X,finite,read,pos,visits⟩ := h
  let _ := finite
  exact ⟨model,keys,dist,X,finite,read,pos,fun u => realize (keys u) _ _ (visits u)⟩
end CST2.FlowNeedSwitch
#print axioms CST2.FlowNeedSwitch.mono
#print axioms CST2.FlowNeedSwitch.compile
