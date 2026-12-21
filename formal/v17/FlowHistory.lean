import FlowCore
import FlowFrame

/-! A single history clocks all three kinds of operation. The state
contains the remaining non-tree allowance. Every rate block used by a
transition must be present in the actual permutation log at that step. -/
open scoped Classical
noncomputable section
namespace CST2.FlowHistory
open GateReceipt JointCodec FramedKey FlowOwner PermPath ConcreteTrace
open JointSpace TreeMachine JointProgram FlowCore
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

variable {P R X V U B : Type} {l : Label} {t : ℕ}
    {labels : GateTape.Labels P (Ordinary R t)} [Nonempty (K P R)]
    (g : Driver l labels V U) (a : ℕ) (w : executions (Cell l labels X B))

inductive Replay : ℕ → State V → Graph → U → Graph → Prop
  | zero {s G} : Replay 0 s G (g.output s.2) G
  | halt {n s G} (h : instruction g a s = .halt) :
      Replay (n+1) s G (g.output s.2) G
  | tree {n s G u L i f} (h : instruction g a s = .tree i f)
      (more : Replay n (s.1,f (w (.inl (some i))).2) G u L) :
      Replay (n+1) s G u L
  | work {n s G u L d j f} (h : instruction g a s = .work d j f)
      (more : Replay n (s.1-1,f (w (task d j)).2) G u L) :
      Replay (n+1) s G u L
  | frame {n s G u L k m fit f H} (h : instruction g a s = .frame k m fit f)
      (sub : G ⊆ H) (cap : H.card ≤ G.card + (PadKey.padded l (wire labels k)).length + m)
      (rates : ReadGraphFrames.Produced l (wire labels k) 0 H
        (FlowOwner.read l labels k fit (w (idx k))))
      (more : Replay n (s.1-((PadKey.padded l (wire labels k)).length+m),
          f (FlowOwner.read l labels k fit (w (idx k)))) H u L) :
      Replay (n+1) s G u L

variable {g a w} {n : ℕ} {s : State V} {G L : Graph} {u : U}
theorem later (run : Replay g a w n s G u L) : G ⊆ L := by
  induction run with
  | zero | halt => exact Finset.Subset.refl _
  | tree _ _ ih | work _ _ ih => exact ih
  | frame h sub cap rates _ ih => exact sub.trans ih

end CST2.FlowHistory
#print axioms CST2.FlowHistory.later
