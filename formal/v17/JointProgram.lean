import JointSpace
import JointCoin
import JointPlan
import JointReturn

/-! Pre-sample the finite tree tape and the independent initialization.
The transcript is stamped by the bounded tree machine on every stop,
including both cutoffs. The continuation may ask arbitrary adaptive
permutation queries and use further coins. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.JointProgram
open ConcreteTrace FramedKey StreamFramed StreamGroup PermPath TreeMachine
open JointSpace FramedProfile RawProfile CheckedLog
set_option maxHeartbeats 4600000
set_option maxRecDepth 9500

abbrev Query (U : Type) := PermProgram.Program (PadKey.Block × Capacity) U
variable {X H S B U K : Type} {t : ℕ} {l : Label}
    (P : TreeProgram.Plan (Private X) H S B digest t)
    (c : Other (Private X) digest t → Query U)

def stamped (w : Coins X t) (u : U) : End S B U :=
  ⟨u,_,TreeMachine.lines (TreeProgram.machine P) w⟩
def branch (w : Coins X t) : Experiment S B U := JointReturn.map (stamped P w) (c w.1)

variable [Fintype X] [Nonempty X] [Nonempty U]
    (label : Label) (ht : t ≤ 2^128)

def program : Experiment S B U :=
  .coin (PermProgram.flat (Coins X t)) (branch P c)

def laws (w : Coins X t) : Sampled label t (branch P c w) :=
  (JointReturn.sample label ht (c w.1) (stamped P w)).choose

omit [Fintype X] [Nonempty X] in
theorem stamped_out (w : Coins X t) (v : Sample label t (laws P c label ht w).n) :
    ∃ u, (laws P c label ht w).out v = stamped P w u :=
  (JointReturn.sample label ht (c w.1) (stamped P w)).choose_spec v

abbrev law : Sampled label t (program P c) := JointCoin.merge (laws P c label ht)
abbrev Bank := JointCoin.Bank (laws P c label ht)

instance bank_live : Nonempty (Bank P c label ht) :=
  ⟨fun i => ⟨0,(laws P c label ht i).pos⟩⟩

variable (owner : Address l t → K)
abbrev Cells := Y owner X (Bank P c l ht)

def sample (w : executions (Cells P c ht owner)) : Sample l t (law P c l ht).n :=
  let z := StreamGroup.pack (group owner) (read owner X (Bank P c l ht)) w
  StreamGlobal.factor.symm (z.1, spare (JointCoin.index (laws P c l ht)) z.2)

def edges (w : executions (Cells P c ht owner)) := (law P c l ht).graph (sample P c ht owner w)

theorem chosen (w : executions (Cells P c ht owner)) :
    JointCoin.select (laws P c l ht) (sample P c ht owner w) = actual owner w :=
  JointSpace.pick (JointCoin.index (laws P c l ht))
    (l:=l) (K:=K) (fun j => (w j).2)

theorem records (w : executions (Cells P c ht owner)) :
    ∃ u, (law P c l ht).out (sample P c ht owner w) = stamped P (actual owner w) u := by
  rw [(JointCoin.at_branch (laws P c l ht) _ _ (chosen P c ht owner w)).1]
  exact stamped_out P c l ht _ _

theorem unpack (v : Address l t → PadKey.Block)
    (u : OtherCoins l t K X (Bank P c l ht)) :
    sample P c ht owner ((StreamGroup.pack (group owner) (read owner X (Bank P c l ht))).symm (v,u)) =
    StreamGlobal.factor.symm (v,spare (JointCoin.index (laws P c l ht)) u) := by
  unfold sample
  rw [Equiv.apply_symm_apply]
  rfl

end CST2.JointProgram
#print axioms CST2.JointProgram.stamped_out
#print axioms CST2.JointProgram.chosen
#print axioms CST2.JointProgram.records
#print axioms CST2.JointProgram.unpack
