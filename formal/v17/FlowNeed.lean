import FlowNeedEnd
import FlowNeedSwitch
import PhaseVisit

/-! Transcript requirements are indexed only by a supply of typed
observations. No machine, execution time, ledger, or script is an
argument of Need. Its transport theorem converts observations to
actual reads and its monotonicity theorem permits later emission. -/
open scoped Classical
noncomputable section
namespace CST2.FlowNeed
open GatePath FreshOrder WorkNumbers PhaseDesk PhaseDeskRead
open ReverseBatch ProtocolPath PathEvents
open Tensor Lift Coordinates RecordGeometry CST2.Bind Head PathOpening
set_option maxHeartbeats 3300000
set_option maxRecDepth 7600

abbrev Supply := FlowNeedBase.Supply
abbrev Extends {J : Type} (S S' : Supply J) := FlowNeedBase.Extends S S'
variable {J : Type} {S S' : Supply J}
variable {E : Type} [Field E] [Fintype E]

def PathNeed (S : Supply J) {X : Type} {N T d : ℕ} {a : State E X N} : Path E a T d → Prop
  | .last u draw x y η _ _ ps _ =>
      FlowNeedEnd.Last S u T draw x y η ps
  | @Path.step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      f g j u π shift flat e κ v _ _ _ _ _ _ _ _ rest =>
      let parents := Restore.parents f.D f.f f.g f.mask (bound rest)
      let b := data u π shift (flat ∘ pick parents (CubicLock.key e) κ)
      FlowNeedSwitch.Need S f g j e v b T (bound rest) ∧ PathNeed S rest

theorem path_mono (ext : Extends S S') {X : Type} {N T d : ℕ} {a : State E X N}
    (p : Path E a T d) (h : PathNeed S p) : PathNeed S' p := by
  induction p with
  | last u draw x y η ν a ps wire =>
    rw [PathNeed] at h ⊢
    exact FlowNeedEnd.mono ext h
  | step f g j u π shift flat e κ v key batch l k hd hg hj hdt rest ih =>
    rw [PathNeed] at h ⊢
    exact ⟨FlowNeedSwitch.mono ext h.1,ih h.2⟩

variable {F K C : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
    [Fintype C] {a b : ℕ}

def Need (S : Supply J) (o : Transcript F K C a b) : Prop :=
  FlowNeedBase.One S (fun z => ¬Valid K o.D o.Y o.T o.m z) o.z ∧
  (Valid K o.D o.Y o.T o.m o.z →
    FlowNeedBase.One S
      (fun y => y ∈ sampleFailures o.D o.Y o.T o.q₀ o.q) o.w ∧
    (o.w ∉ sampleFailures o.D o.Y o.T o.q₀ o.q →
      PathNeed S o.tail))

theorem mono (ext : Extends S S') {o : Transcript F K C a b}
    (h : Need S o) : Need S' o :=
  ⟨FlowNeedBase.one ext h.1,fun hz =>
    ⟨FlowNeedBase.one ext (h.2 hz).1,fun ok =>
      path_mono ext o.tail ((h.2 hz).2 ok)⟩⟩

variable {P H : Type} [DecidableEq J] {Y : J → Type} {r : Profile}
    (M : Machine Y H) (start : H) (D : Codec P Y) (A : Dispatch H D r)
    (w : ∀ j, Y j) (t : ℕ)

theorem path {X : Type} {N T d : ℕ} {a : State E X N}
    (p : Path E a T d) (h : PathNeed S p)
    (read : Extends S (FlowNeedEnd.Visit M start D A w t)) :
    PhaseVisit.PathVisits M start D A w t p := by
  induction p with
  | last u draw x y η ν a ps wire =>
    rw [PathNeed] at h
    rw [PhaseVisit.PathVisits]
    exact FlowNeedEnd.compile M start D A w t h read
  | step f g j u π shift flat e κ v key batch l k hd hg hj hdt rest ih =>
    rw [PathNeed] at h
    rw [PhaseVisit.PathVisits]
    exact ⟨FlowNeedSwitch.compile M start D A w t h.1 read,ih h.2⟩

theorem compile (o : Transcript F K C a b) (h : Need S o)
    (read : ∀ (k : J) {X : Type} [Fintype X] (p : X → Prop) (x : X),
      S k p x → Read M start D w A t k p x) :
    PhaseVisit.Reads M start D A w t o := by
  have ext : Extends S (FlowNeedEnd.Visit M start D A w t) := read
  exact ⟨FlowNeedBase.one ext h.1,fun hz =>
    ⟨FlowNeedBase.one ext (h.2 hz).1,fun ok =>
      path M start D A w t o.tail ((h.2 hz).2 ok) ext⟩⟩
end CST2.FlowNeed
#print axioms CST2.FlowNeed.path_mono
#print axioms CST2.FlowNeed.mono
#print axioms CST2.FlowNeed.path
#print axioms CST2.FlowNeed.compile
