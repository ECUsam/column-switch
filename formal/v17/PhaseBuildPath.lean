import PhaseBuildSwitch
import PhaseBuildEnd

/-! The input is the reverse path itself. In a step the parent set,
the target old state, and the sample and cancellation data are recomputed
from that constructor, not read from a second transcript. -/
open scoped Classical
noncomputable section
namespace CST2.PhaseBuildPath
open GatePath GateReceipt FreshOrder WorkNumbers PhaseKeys PhaseHook
open ReverseBatch ProtocolPath PathEvents
set_option maxHeartbeats 3200000
set_option maxRecDepth 7200
variable {J P H : Type} [DecidableEq J] {Y : J → Type} {r : Profile}
    (M : Machine Y H) (start : H) (D : Codec P Y) (desk : Desk D r)
    (w : ∀ j, Y j) (t : ℕ)

variable {E : Type} [Field E] [Fintype E]

def Reads {X : Type} {N T d : ℕ} {a : State E X N} : Path E a T d → Prop
  | .last u draw x y η _ _ ps _ =>
      PhaseBuildEnd.Last M start D desk w t u T draw x y η ps
  | @Path.step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      f g j u π shift flat e κ v _ _ _ _ _ _ _ _ rest =>
      let S := Restore.parents f.D f.f f.g f.mask (bound rest)
      let b := data u π shift (flat ∘ pick S (CubicLock.key e) κ)
      PhaseBuildSwitch.Reads M start D desk w t f g j e v b T (bound rest) ∧ Reads rest

theorem compile {X : Type} {N T d : ℕ} {a : State E X N} (p : Path E a T d)
    (h : Reads M start D desk w t p) :
    Nonempty (Script M start D desk w t (events p)) := by
  induction p with
  | last u draw x y η ν a ps wire =>
    rw [Reads] at h
    rw [events]
    exact PhaseBuildEnd.terminal M start D desk w t u draw x y η ps h
  | step f g j u π shift flat e κ v key batch l k hd hg hj hdt rest ih =>
    rw [Reads] at h
    rw [events]
    exact PhaseBuildSwitch.compile M start D desk w t π h.1 (ih h.2)

end CST2.PhaseBuildPath
#print axioms CST2.PhaseBuildPath.compile
