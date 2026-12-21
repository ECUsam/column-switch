import FlowActual
import FlowCharges
import PhaseDeskRates

/-! Build the full accounting record. An observer of a reserved tree
coordinate is idle in both the keyed-stream and the work ledger. -/
open scoped Classical
noncomputable section
namespace CST2.FlowLedger
open JointCodec FramedKey ConcreteTrace JointSpace TreeMachine
open JointProgram FlowOwner FlowCore FlowActual WorkNumbers
set_option maxHeartbeats 4600000
set_option maxRecDepth 22600

variable {X H S B P R V U : Type} {t : ℕ} {l : Label}
    {labels : GateTape.Labels P (Ordinary R t)}
    [Fintype X] [Nonempty X] [Nonempty U]
    [Nonempty (K P R)] [DecidableEq (K P R)]
    (plan : TreeProgram.Plan (Private X) H S B digest t)
    (g : Driver l labels V U) (a b : ℕ) (ht : t ≤ 2^128)
    {r : Profile} (fit : ∀ p, (PadKey.padded l (labels.gate p)).length ≤ t)
    (stage : P → PhaseKeys.StageId r)

abbrev aux := Bank (FuelTree.plan plan a b) (command g a b X) l ht
abbrev tape := FlowActual.Y (FuelTree.plan plan a b) g a b ht
abbrev exec := FlowCore.machine g a X (aux plan g a b ht)
abbrev codec := FlowCodec.codec l labels X (aux plan g a b ht) fit stage

def rates : PhaseDeskRates.Rates (codec plan g a b ht fit stage) r :=
  ⟨stage,fun _ => rfl⟩

def book (hab : a+b ≤ t) (hr : r ∈ profiles) (child : B → Bool → digest) :
    FlowIdleBook.Checks (FuelTree.plan plan a b) (command g a b X) ht (owner l labels)
      (exec plan g a b ht) (start g a b) (codec plan g a b ht fit stage) r where
  hr := hr
  R := Ordinary R t
  labels := labels
  serial := serial P R t
  kinds := FlowCodec.kinds
  addr := JointWire.addr (t:=t) labels (exec plan g a b ht) (start g a b) (serial P R t)
  first w := FlowIdleBook.first labels _ _ _ _ w l _ FlowCodec.kinds
    (FlowBalance.hit (codec plan g a b ht fit stage) (fun _ => rfl)
      (FlowActual.actual (FuelTree.plan plan a b) g a b ht w))
  record := FlowCharges.record plan a b (command g a b X) ht (l:=l) (labels:=labels)
  child := child
  extra _ := b
  close w := FlowCharges.close plan a b (command g a b X) ht g (codec plan g a b ht fit stage) w
  budget w := FlowCharges.budget plan a b (command g a b X) ht g (codec plan g a b ht fit stage)
    (fun _ => rfl) hab w (FlowActual.actual (FuelTree.plan plan a b) g a b ht w)

theorem money (hab : a+b ≤ t) (hr : r ∈ profiles) (child : B → Bool → digest)
    (w : executions (tape plan g a b ht)) :
    (TreeProgram.machine (JointLedger.planOn (FuelTree.plan plan a b) (command g a b X) ht
      (owner l labels))).m (JointLedger.coins (FuelTree.plan plan a b) (command g a b X) ht
      (owner l labels) w) +
    (JointProgram.edges (FuelTree.plan plan a b) (command g a b X) ht (owner l labels) w).card +
    b + (GateTiming.run (exec plan g a b ht) (start g a b) (codec plan g a b ht fit stage) t w).work.card ≤ t :=
  (book plan g a b ht fit stage hab hr child).budget w

end CST2.FlowLedger
#print axioms CST2.FlowLedger.money
