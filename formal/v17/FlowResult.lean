import FlowHistory
import GateOrder

open Finset
open scoped Classical
noncomputable section
namespace CST2.FlowResult
open GateReceipt JointCodec FramedKey FlowOwner PermPath ConcreteTrace
open JointSpace TreeMachine JointProgram FlowCore FlowHistory
set_option maxHeartbeats 3000000
set_option maxRecDepth 13600
variable {P R X V U B : Type} {l : Label} {t : ℕ}
    {labels : GateTape.Labels P (Ordinary R t)} [Nonempty (K P R)]
    (g : Driver l labels V U) (a : ℕ) (w : executions (Cell l labels X B))

theorem output {n : ℕ} {s : State V} {G L : Graph} {u : U}
    (r : Replay g a w n s G u L) :
    g.output (GateOrder.state (FlowCore.machine g a X B) w n s).2 = u := by
  induction r with
  | zero => rfl
  | halt h => rw [GateOrder.state,stops g a X B _ h]
  | tree h _ ih | work h _ ih | frame h _ _ _ _ ih =>
    rw [GateOrder.state]
    simp only [FlowCore.machine,h,position,update]
    exact ih

end CST2.FlowResult
#print axioms CST2.FlowResult.output
