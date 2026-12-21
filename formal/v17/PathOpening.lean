import PathEvents
import FinishHead

/-! A complete algebraic opening, typed by its visible table and
challenge. The tail is built only with last and step. -/
open scoped Classical
noncomputable section
namespace CST2.PathOpening
open Tensor Lift Coordinates RecordGeometry CST2.Bind Head
set_option maxHeartbeats 2600000
set_option maxRecDepth 6200

structure Transcript (F K C : Type) [Field F] [Field K] [Algebra F K]
    [Fintype K] [Fintype C] (a b : ℕ) where
  visible : ℕ
  n : ℕ
  T : ℕ
  L : ℕ
  m : ℕ
  addr : Fin visible ↪ Fin n
  D : Fin visible → Word Bool b → F
  Y : Fin visible → Word Bool a → F
  z : Word K a × Word K b
  v : K
  q₀ : Claim F K a b
  q : C → Claim F K a b
  w : Draw K C a
  star : C
  val : Word Bool a → K
  view : FinishHead.View F K C a b
  answer : K
  count : ℕ
  tail : ProtocolPath.Path K (FinishHead.state D Y q₀ q w addr) T count

variable {F K C : Type} [Field F] [Field K] [Algebra F K]
  [Fintype K] [Fintype C] {a b : ℕ} (o : Transcript F K C a b)

def opening : FinishHead.Opening C o.D o.Y o.T o.z o.v :=
  ⟨o.q₀,o.q,o.w,o.star,o.val,o.view,o.answer,
   FinishHead.connect o.D o.Y o.q₀ o.q o.w o.addr (ProtocolPath.program o.tail)⟩

def success := ReverseChain.correct (HeadExtract.W o.D o.Y o.T o.z o.v)
  (opening o).reader o.answer (opening o).out

variable [Fintype F]

def entries : List Prop :=
  (¬ Valid K o.D o.Y o.T o.m o.z) ::
    (o.w ∈ sampleFailures o.D o.Y o.T o.q₀ o.q) :: PathEvents.events o.tail

theorem exactly : PathEvents.hit (entries o) ↔ (opening o).bad o.m := by
  rw [entries,PathEvents.cons,PathEvents.cons,PathEvents.all]
  rfl

def setupOK : Prop := ListBound F o.D o.T o.L ∧ o.L < Fintype.card F

theorem deterministic (hl : setupOK o) (ha : (opening o).accept)
    (ok : ¬PathEvents.hit (entries o)) : success o :=
  (opening o).correct hl.1 hl.2 ha (fun h => ok ((exactly o).mpr h))

theorem failure_index (hl : setupOK o) (ha : (opening o).accept) (hb : ¬ success o) :
    ∃ i : Fin (entries o).length, (entries o).get i := by
  by_contra h
  apply hb
  apply deterministic o hl ha
  rintro ⟨p,hp,he⟩
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
  exact h ⟨i,he⟩

end CST2.PathOpening
#print axioms CST2.PathOpening.exactly
#print axioms CST2.PathOpening.deterministic
#print axioms CST2.PathOpening.failure_index
