import PhaseVisitEnd
import PhaseVisitSwitch
import PhaseBuild

/-! Every local obligation is a real machine visit to a checked key.
The proof follows the path in the transcript, including the dependence
of a later scalar read on success of the preceding test. -/
open scoped Classical
noncomputable section
namespace CST2.PhaseVisit
open GatePath GateReceipt FreshOrder WorkNumbers PhaseDesk
open ReverseBatch ProtocolPath PathEvents
open Tensor Lift Coordinates RecordGeometry CST2.Bind Head PathOpening OnlineExtraction
set_option maxHeartbeats 3200000
set_option maxRecDepth 7500
variable {J P H : Type} [DecidableEq J] {Y : J → Type} {r : Profile}
    (M : Machine Y H) (start : H) (D : Codec P Y) (A : Dispatch H D r)
    (w : ∀ j, Y j) (t : ℕ)

variable {E : Type} [Field E] [Fintype E]

def PathVisits {X : Type} {N T d : ℕ} {a : State E X N} : Path E a T d → Prop
  | .last u draw x y η _ _ ps _ =>
      PhaseVisitEnd.Last M start D A w t u T draw x y η ps
  | @Path.step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      f g j u π shift flat e κ v _ _ _ _ _ _ _ _ rest =>
      let S := Restore.parents f.D f.f f.g f.mask (bound rest)
      let b := data u π shift (flat ∘ pick S (CubicLock.key e) κ)
      PhaseVisitSwitch.Reads M start D A w t f g j e v b T (bound rest) ∧ PathVisits rest

theorem path [∀ j, Nonempty (Y j)] {X : Type} {N T d : ℕ} {a : State E X N}
    (p : Path E a T d) (h : PathVisits M start D A w t p) :
    PhaseBuildPath.Reads M start D (desk M start D A t) w t p := by
  induction p with
  | last u draw x y η ν a ps wire =>
    rw [PathVisits] at h
    rw [PhaseBuildPath.Reads]
    exact PhaseVisitEnd.terminal M start D A w t u draw x y η ps h
  | step f g j u π shift flat e κ v key batch l k hd hg hj hdt rest ih =>
    rw [PathVisits] at h
    rw [PhaseBuildPath.Reads]
    exact ⟨PhaseVisitSwitch.compile M start D A w t h.1,ih h.2⟩

variable {F K C : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
    [Fintype C] {a b : ℕ}

def Reads (o : Transcript F K C a b) : Prop :=
  PhaseVisitEnd.One M start D A w t (fun z => ¬Valid K o.D o.Y o.T o.m z) o.z ∧
  (Valid K o.D o.Y o.T o.m o.z →
    PhaseVisitEnd.One M start D A w t
      (fun y => y ∈ sampleFailures o.D o.Y o.T o.q₀ o.q) o.w ∧
    (o.w ∉ sampleFailures o.D o.Y o.T o.q₀ o.q →
      PathVisits M start D A w t o.tail))

theorem compile [∀ j, Nonempty (Y j)] (o : Transcript F K C a b)
    (h : Reads M start D A w t o) :
    PhaseBuild.Reads M start D (desk M start D A t) w t o :=
  ⟨PhaseVisitEnd.key M start D A w t h.1,fun hz =>
    ⟨PhaseVisitEnd.key M start D A w t (h.2 hz).1,fun ok =>
      path M start D A w t o.tail ((h.2 hz).2 ok)⟩⟩
end CST2.PhaseVisit
#print axioms CST2.PhaseVisit.path
#print axioms CST2.PhaseVisit.compile
