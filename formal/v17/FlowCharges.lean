import FlowIdleBook
import FlowBalance
import FuelTree

/-! Reserve a reads and b registrations, charging the controller its
remaining allowance for framed transitions and all work lookups.
These facts apply pointwise to any replay with the sampled final log. -/
open scoped Classical
noncomputable section
namespace CST2.FlowCharges
open JointCodec FramedKey ConcreteTrace JointSpace TreeMachine
open JointProgram JointLedger FlowCore FlowHistory
set_option maxHeartbeats 3000000
set_option maxRecDepth 21000

theorem combine {m a b t e n w : ℕ} (hab : a+b ≤ t) (tree : m ≤ a)
    (cost : e+n ≤ t-a-b) (work : w ≤ n) : m+e+b+w ≤ t := by
  omega

variable {X H S B Z P R V U : Type} {t : ℕ} {l : Label}
    {labels : GateTape.Labels P (Ordinary R t)}
    [Fintype X] [Nonempty X] [Nonempty Z]
    [Nonempty (K P R)] [DecidableEq (K P R)]
    (plan : TreeProgram.Plan (Private X) H S B digest t) (a b : ℕ)
    (c : Other (Private X) digest t → Query Z) (ht : t ≤ 2^128)
    (g : Driver l labels V U)
    (D : GatePath.Codec P (Cells (FuelTree.plan plan a b) c ht (FlowOwner.owner l labels)))
    (hd : ∀ j, D.decode j = FlowCodec.decode j)
    (hab : a+b ≤ t)
    (w : executions (Cells (FuelTree.plan plan a b) c ht (FlowOwner.owner l labels)))
    {u : U}

abbrev record : TreeSpent.Book (planOn (FuelTree.plan plan a b) c ht (FlowOwner.owner l labels)) :=
  FuelTree.adaptBook plan a b
    (atRest (X:=X) (B:=Bank (FuelTree.plan plan a b) c l ht) (FlowOwner.owner l labels))

omit [Fintype X] [Nonempty X] in
theorem close :
    TreeSpent.Closed (planOn (FuelTree.plan plan a b) c ht (FlowOwner.owner l labels))
      (record plan a b c ht (l:=l) (labels:=labels))
      (coins (FuelTree.plan plan a b) c ht (FlowOwner.owner l labels) w)
      (GateTiming.run (machine g a X (Bank (FuelTree.plan plan a b) c l ht))
        (start g a b) D t w).keys b :=
  FuelTree.adaptClosed plan a b _ _ _

include hd hab in
theorem budget (hist : Replay (X:=X) (B:=Bank (FuelTree.plan plan a b) c l ht)
    g a w t (start g a b) ∅ u
    (JointProgram.edges (FuelTree.plan plan a b) c ht (FlowOwner.owner l labels) w)) :
    (TreeProgram.machine (planOn (FuelTree.plan plan a b) c ht
      (FlowOwner.owner l labels))).m
      (coins (FuelTree.plan plan a b) c ht (FlowOwner.owner l labels) w) +
    (JointProgram.edges (FuelTree.plan plan a b) c ht (FlowOwner.owner l labels) w).card + b +
    (GateTiming.run (machine g a X (Bank (FuelTree.plan plan a b) c l ht))
      (start g a b) D t w).work.card ≤ t := by
  have h := FlowBalance.balance D hd hist
  rw [Finset.card_empty,Nat.zero_add] at h
  exact combine hab (FuelTree.adaptCap plan a b _ _) h
    (FlowGrind.bound (machine g a X (Bank (FuelTree.plan plan a b) c l ht))
      (start g a b) D w t)

end CST2.FlowCharges
#print axioms CST2.FlowCharges.combine
#print axioms CST2.FlowCharges.close
#print axioms CST2.FlowCharges.budget
