import PhaseBuildTurn
import PhaseBuildRead

/-! Six actual failure predicates use five distinct coordinates of
the same frozen tape. The old sample and old batch cancellation share
one coordinate. The subsequent script is kept intact. -/
open scoped Classical
noncomputable section
namespace CST2.PhaseBuildSwitch
open GatePath GateReceipt FreshOrder WorkNumbers PhaseKeys PhaseHook PhaseBuildRead
open ReverseFold DrawLaw BatchLaw ReplyModel PhaseBuildTurn
set_option maxHeartbeats 2600000
set_option maxRecDepth 7200
variable {J P H : Type} [DecidableEq J] {Y : J → Type} {r : Profile}
    (M : Machine Y H) (start : H) (D : Codec P Y) (desk : Desk D r)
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
  ∃ h : Model f g j e v T, Nonempty (Five M start D desk w t (early h)
    (FiveKeys.lock e (Restore.parents f.D f.f f.g f.mask T))
    (sample d T₀) (cancel d) (folds h) v)

theorem compile {d : Data E (Fin R → E) I N s} {T₀ : ℕ} {xs : List Prop}
    (π : (Fin 27 ⊕ Unit ⊕ I) ≃ Fin s)
    (h : Reads M start D desk w t f g j e v d T₀ T)
    (rest : Nonempty (Script M start D desk w t xs)) :
    Nonempty (Script M start D desk w t
      (FiveKeys.lock e (Restore.parents f.D f.f f.g f.mask T) v ::
       sample d T₀ v :: cancel d v ::
       fault f T :: ((f.t ≠ 0 ∧ f.t ≠ 1) ∧ fault g T) ::
       (((f.t ≠ 0 ∧ f.t ≠ 1) ∧ (g.t ≠ 0 ∧ g.t ≠ 1)) ∧ fault j T) :: xs)) := by
  obtain ⟨model,keys⟩ := h
  have pos := (v.2.1.1 (π (.inl 0))).isLt
  let _ : NeZero N := ⟨Nat.ne_of_gt ((Nat.zero_le _).trans_lt pos)⟩
  have out := PhaseBuildRead.switch M start D desk w (prefixes model d T₀) keys rest
  rw [PhaseBuildTurn.first model,PhaseBuildTurn.second model,PhaseBuildTurn.third model] at out
  exact out

end CST2.PhaseBuildSwitch
#print axioms CST2.PhaseBuildSwitch.compile
