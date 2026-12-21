import PhaseDeskKeys
import PhaseBuildOp

/-! For each switch, all five visits must select tests on their
prescribed coordinates of one tape and agree with their decoded values.
The observed keys must be distinct, the times need not be supplied. -/
open scoped Classical
noncomputable section
namespace CST2.PhaseVisitSwitch
open GatePath GateReceipt FreshOrder WorkNumbers PhaseDesk PhaseDeskRead
open ReverseFold DrawLaw BatchLaw ReplyModel PhaseBuildTurn
set_option maxHeartbeats 3200000
set_option maxRecDepth 7200
variable {J P H : Type} [DecidableEq J] {Y : J → Type} {r : Profile}
    (M : Machine Y H) (start : H) (D : Codec P Y) (deskOp : Dispatch H D r)
    (w : ∀ j, Y j) (t : ℕ)
variable {E I V W A U B : Type} [Field E] [Fintype E] [Fintype I]
    [AddCommGroup V] [Module E V] [Fintype V]
    [AddCommGroup W] [Module E W] [Fintype W]
    [AddCommGroup A] [Module E A] [Fintype A]
    [AddCommGroup U] [Module E U] [AddCommGroup B] [Module E B]
    {n m N s R T : ℕ}
    {f : Step E (Fin n) V U} {g : Step E (Fin n) W B} {j : Step E (Fin n) A E}
    {e : (Fin m → E) ≃ₗ[E] Pair E V}
    {v : Tape (Fin R → E) (Batch E I N s) E}

def Reads (f : Step E (Fin n) V U) (g : Step E (Fin n) W B)
    (j : Step E (Fin n) A E) (e : (Fin m → E) ≃ₗ[E] Pair E V)
    (v : Tape (Fin R → E) (Batch E I N s) E)
    (d : Data E (Fin R → E) I N s) (T₀ T : ℕ) : Prop :=
  ∃ h : Model f g j e v T, ∃ keys : Fin 5 → J, Function.Injective keys ∧
    ∃ X : Fin 5 → Type, ∃ finite : ∀ u, Fintype (X u),
    ∃ read : ∀ u, Tape (Fin R → E) (Batch E I N s) E → X u,
    (∀ u, TapeFees.Read _ _ _ (X u) u (read u)) ∧
    (∀ u, letI := finite u; Read M start D w deskOp t (keys u)
      (PhaseBuildOp.test h d T₀ u (read u)) (read u v))

theorem compile [∀ j, Nonempty (Y j)] {d : Data E (Fin R → E) I N s} {T₀ : ℕ}
    (h : Reads M start D deskOp w t f g j e v d T₀ T) :
    PhaseBuildSwitch.Reads M start D (desk M start D deskOp t) w t f g j e v d T₀ T := by
  obtain ⟨model,keys,dist,X,finite,read,pos,visits⟩ := h
  let _ := finite
  exact ⟨model,⟨PhaseDeskKeys.five dist X read pos visits⟩⟩
end CST2.PhaseVisitSwitch
#print axioms CST2.PhaseVisitSwitch.compile
