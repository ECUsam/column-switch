import PhaseBuildPath

/-! Assemble exactly PathOpening.entries from the transcript and
local reads. No substitute failure list, potential inequality, route,
or script is part of Sources. The second key is needed only on a
valid anchor, and a successful projection opens the tail. -/
open scoped Classical
noncomputable section
namespace CST2.PhaseBuild
open GatePath GateReceipt FreshOrder WorkNumbers PhaseKeys PhaseHook PhaseBuildRead
open Tensor Lift Coordinates RecordGeometry CST2.Bind Head PathOpening OnlineExtraction
set_option maxHeartbeats 3000000
set_option maxRecDepth 7500
variable {J P H : Type} [DecidableEq J] {Y : J → Type} {r : Profile}
    (M : Machine Y H) (start : H) (D : Codec P Y) (desk : Desk D r)
    {I F K C : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
    [Fintype C] {a b : ℕ}

def Reads (w : ∀ j, Y j) (t : ℕ) (o : Transcript F K C a b) : Prop :=
  Nonempty (Key M start D desk w t (fun z => ¬Valid K o.D o.Y o.T o.m z) o.z) ∧
  (Valid K o.D o.Y o.T o.m o.z →
    Nonempty (Key M start D desk w t
      (fun y => y ∈ sampleFailures o.D o.Y o.T o.q₀ o.q) o.w) ∧
    (o.w ∉ sampleFailures o.D o.Y o.T o.q₀ o.q →
      PhaseBuildPath.Reads M start D desk w t o.tail))

theorem compile (w : ∀ j, Y j) {t : ℕ} (o : Transcript F K C a b)
    (h : Reads M start D desk w t o) :
    Nonempty (Script M start D desk w t (entries o)) := by
  rw [entries]
  refine PhaseBuildRead.scalar M start D desk w
    (f:=fun z => ¬Valid K o.D o.Y o.T o.m z) (x:=o.z) h.1 ?_
  intro hz
  obtain ⟨key,tail⟩ := h.2 (of_not_not hz)
  exact PhaseBuildRead.scalar M start D desk w
    (f:=fun y => y ∈ sampleFailures o.D o.Y o.T o.q₀ o.q) (x:=o.w) key fun ok =>
    PhaseBuildPath.compile M start D desk w t o.tail (tail ok)

variable (tr : (∀ j, Y j) → I → Transcript F K C a b)
    (exec : (∀ j, Y j) → I → Prop) {t : ℕ}

def Sources (t : ℕ) : Prop :=
  ∀ x i, ready tr exec x i → Reads M start D desk x t (tr x i)

def schedule (h : Sources M start D desk tr exec t) :
    Schedule M start D desk tr exec t :=
  fun x i hi => Classical.choice (compile M start D desk x (tr x i) (h x i hi))

theorem cover [∀ j, Fintype (Y j)] (h : Sources M start D desk tr exec t)
    (hr : r ∈ profiles) :
    GateLocal.Cover M start D (invoice tr exec
      (routing M start D desk tr exec (schedule M start D desk tr exec h))) r :=
  PhaseHook.cover M start D desk tr exec (schedule M start D desk tr exec h) hr

end CST2.PhaseBuild
#print axioms CST2.PhaseBuild.compile
#print axioms CST2.PhaseBuild.cover
