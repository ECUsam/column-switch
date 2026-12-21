import RawProfile

/-! A direct transfer on the actual independent execution space.
Only the charged stream count, registration bound and pointwise total
enter the coupling. In particular a freshly observed tree answer need
not identify any permutation edge. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.FlowIdleCore
open ConcreteTrace WorkNumbers FramedKey PermPath PathOpening
open CheckedLog RawProfile OnlineExtraction
set_option maxHeartbeats 3300000
set_option maxRecDepth 12000

variable {J H P S B X U I V F L C : Type} [DecidableEq J] {Y : J → Type}
  {t a b : ℕ} {r : Profile} [Field F] [Field L] [Algebra F L] [Fintype F] [Fintype L] [Fintype C]
  [∀ j, Fintype (Y j)] [∀ j, Nonempty (Y j)] [Fintype J] [Fintype X]
  {M : FreshOrder.Machine Y H} {s : H} {D : GatePath.Codec P Y}
  (trees : TreeMachine.Machine X S B digest t) (iso : executions Y ≃ TreeMachine.Tape X digest t)
  (context : executions Y → U)

def result (w : executions Y) : End S B U :=
  ⟨context w,_,TreeMachine.lines trees (iso w)⟩

theorem bound (c : Experiment S B U) (graph : executions Y → Graph)
    (tr : RawTrace.Run xorRate t (result trees iso context) graph ∅ c univ)
    (child : B → Bool → digest) (extra : executions Y → ℕ)
    (hr : r ∈ profiles) (lo : 1 ≤ t) (hi : t ≤ 2^128)
    (roots : ∀ w, (TreeMachine.rows trees (iso w)).length ≤
      (GateTiming.run M s D t w).keys.card + extra w)
    (count : ∀ w, (GateTiming.run M s D t w).keys.card ≤ (graph w).card)
    (budget : ∀ w, trees.m (iso w) + (graph w).card + extra w +
      (GateTiming.run M s D t w).work.card ≤ t)
    (R : Reader U I S B V F L C a b)
    (skip : executions Y → Prop) (rate : ProductAverage.prob skip ≤ r.setup)
    (desk : PhaseKeys.Desk D r)
    (head : ∀ w i, R.complete (context w) i → ¬skip w → setupOK (R.transcript (context w) i))
    (steps : ∀ w i, R.complete (context w) i → ¬skip w →
       (opening (R.transcript (context w) i)).accept →
       PhaseHook.Script M s D desk w t (entries (R.transcript (context w) i))) :
    PermBridge.mass t c (fun z => failed R child z = true) <
      (875020/1000000)*t/WorkBudget.K := by
  let scripts : PhaseHook.Schedule M s D desk (data R context) (doneAt R context skip) t :=
    fun w i h => steps w i h.1.2 h.1.1 h.2.2
  let routes := PhaseHook.routing M s D desk (data R context) (doneAt R context skip) scripts
  let bill := invoice (data R context) (doneAt R context skip) routes
  let book := GateAssemble.ledger M s D bill hr
    (PhaseHook.cover M s D desk (data R context) (doneAt R context skip) scripts hr)
  let reg := TreeMachine.data trees iso book child (fun w => (graph w).card) extra
    (Fintype.card_fin _) roots count budget
  obtain ⟨oracle,nodes,ev⟩ := RawRead.terminal (failed R child) tr
  rw [ev (fun y => y = true)]
  apply OnlineExtraction.paper
  have h := OnlineLoss.transfer oracle (failed R child ∘ result trees iso context)
    (fun w => (graph w).card) (fun b => b = true)
    (OnlineCells.realize (PermCells.certify nodes))
  apply h.trans_lt
  apply CoupledBudget.causal book reg R.decode _ skip hr lo hi rate
  intro w hw _ clear bad
  change failed R child (result trees iso context w) = true at bad
  rw [failed,decide_eq_true_eq] at bad
  obtain ⟨i,ho,_,ha,hf⟩ := bad
  have ok : ready (data R context) (doneAt R context skip) w i :=
    ⟨⟨hw,ho⟩,head w i ho hw,ha⟩
  obtain ⟨j,hj⟩ := ProtocolCharge.locate _ (routes w i ok) ok.2.1 ha hf
  exact clear j ⟨i,ok,hj⟩

end CST2.FlowIdleCore
#print axioms CST2.FlowIdleCore.bound
