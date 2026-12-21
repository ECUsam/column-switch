import CheckedLog
import CodeHead
import CodeBridge

/-! The event is computed on the terminal log of the raw program.
The only script obligations refer to completed openings in good setups.
There is no hypothesis identifying a compiled tree or its output bit. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.RawProfile
open ConcreteTrace WorkNumbers FramedKey PermPath LedgerView PathOpening
set_option maxHeartbeats 3500000
set_option maxRecDepth 7200

variable {J S B H P V I F K C U : Type} [DecidableEq J] {Y : J → Type}
  {t a b : ℕ} {r : Profile} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K] [Fintype C]
  {M : FreshOrder.Machine Y H} {s : H} {D : GatePath.Codec P Y}
open CheckedLog Tensor

/-- A head transcript may omit rows or use another basis. These
constructors expose only conditions on code columns and parameters. -/
inductive Head (o : Transcript F K C a b) : Prop
  | baby [CharP F 2013265921] (ht : o.T = 92714) (hl : o.L = 2530)
      (i : Fin o.visible ↪ Fin 262144)
      (e : (Fin 32768 → F) →ₗ[F] (Word Bool b → F)) (hs : Function.Surjective e)
      (cols : ∀ j, o.D j = e (CodeRS.column 32768 (CodeBear.points F 2013265921 31 (i j))))
  | koala [CharP F 2130706433] (ht : o.T = 92714) (hl : o.L = 2530)
      (i : Fin o.visible ↪ Fin 262144)
      (e : (Fin 32768 → F) →ₗ[F] (Word Bool b → F)) (hs : Function.Surjective e)
      (cols : ∀ j, o.D j = e (CodeRS.column 32768 (CodeBear.points F 2130706433 3 (i j))))
  | generated {n k : ℕ} (G : Fin n → Fin k → F) (l : CodeProject.scalarList G o.T o.L)
      (hq : o.L < Fintype.card F) (i : Fin o.visible ↪ Fin n)
      (e : (Fin k → F) →ₗ[F] (Word Bool b → F)) (hs : Function.Surjective e)
      (cols : ∀ j, o.D j = e (G (i j)))

theorem valid {o : Transcript F K C a b} (h : Head o) : setupOK o := by
  cases h with
  | baby ht hl i e hs cols =>
    exact CodeHead.baby o ht hl (by rw [hl]; exact CodeHead.enough _ _ (CodeBear.baby_root F)) i e hs cols
  | koala ht hl i e hs cols =>
    exact CodeHead.koala o ht hl (by rw [hl]; exact CodeHead.enough _ _ (CodeBear.koala_root F)) i e hs cols
  | generated G l hq i e hs cols =>
    exact CodeHead.setupOK o G (CodeBridge.list_bound l) hq i e hs cols

variable [∀ j, Fintype (Y j)] [∀ j, Nonempty (Y j)] [Fintype J]
  (A : Ledger M s D r t S B) (R : Reader U I S B V F K C a b)
  (context : executions Y → U)
  (E : SetupUnion.Events (executions Y) r)
  (desk : PhaseKeys.Desk D r)
  (script : PhaseHook.Schedule M s D desk (data R context)
    (doneAt R context (SetupUnion.bad E)) t)

abbrev Experiment (S B U : Type) := PermProgram.Program (PadKey.Block × PermPath.Capacity) (End S B U)

include script in
theorem bound (c : Experiment S B U)
    (run : RawTrace.Run xorRate t (finish A context) A.graph ∅ c univ)
    (head : ∀ w i, ¬SetupUnion.bad E w → R.complete (context w) i →
      Head (R.transcript (context w) i))
    (ht : 1 ≤ t) (htK : t ≤ 2^128) :
    PermBridge.mass t c (fun z => failed R A.child z = true) <
      (875000001/1000000000)*t/WorkBudget.K := by
  obtain ⟨d,nodes,ev⟩ := RawRead.terminal (failed R A.child) run
  rw [ev (fun y => y = true)]
  exact FixedProfile.bound (data R context) (doneAt R context (SetupUnion.bad E))
    (receipts R context (SetupUnion.bad E) desk script)
    (realize A R context (SetupUnion.bad E) desk script nodes) R.decode (asks R context) ht htK E
    (detected A R context (SetupUnion.bad E) desk script nodes)
    (fun w i hw hi _ => valid (head w i hw hi.2))

include script in
theorem paper (c : Experiment S B U)
    (run : RawTrace.Run xorRate t (finish A context) A.graph ∅ c univ)
    (head : ∀ w i, ¬SetupUnion.bad E w → R.complete (context w) i →
      Head (R.transcript (context w) i))
    (ht : 1 ≤ t) (htK : t ≤ 2^128) :
    PermBridge.mass t c (fun z => failed R A.child z = true) <
      (875020/1000000)*t/WorkBudget.K :=
  (bound A R context E desk script c run head ht htK).trans_le (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by decide +kernel) (Nat.cast_nonneg _)) WorkBudget.posK.le)

end CST2.RawProfile
#print axioms CST2.RawProfile.valid
#print axioms CST2.RawProfile.bound
#print axioms CST2.RawProfile.paper
