import JointActual

/-! Conditional record counts before the ledger is introduced.
There are no premises concerning typing, spending or the distribution
of any record. The construction is uniform in the fixed rate tape. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.JointBare
open ConcreteTrace FramedKey StreamFramed StreamGroup PermPath TreeMachine
open JointSpace FramedProfile RawProfile CheckedLog WorkNumbers LedgerView
open JointProgram JointLedger
set_option maxHeartbeats 840000
set_option maxRecDepth 16800

variable {X H S B U K P V : Type} {t : ℕ} {l : Label} {r : Profile}
    [Fintype X] [Nonempty X] [Nonempty U] [DecidableEq K]
    (plan : TreeProgram.Plan (Private X) H S B digest t)
    (c : Other (Private X) digest t → Query U)
    (ht : t ≤ 2^128) (owner : Address l t → K)

abbrev Rec (S B : Type) := List (TreeFreeze.Entry S B digest) × Graph

def left (w : executions (Cells plan c ht owner)) : Rec S B :=
  (List.ofFn (TreeMachine.lines (TreeProgram.machine (planOn plan c ht owner))
    (coins plan c ht owner w)), JointProgram.edges plan c ht owner w)

def right (w : Sample l t (law plan c l ht).n) : Rec S B :=
  (List.ofFn ((law plan c l ht).out w).entries,(law plan c l ht).graph w)

omit [DecidableEq K] in
theorem point (w : executions (Cells plan c ht owner)) :
    left plan c ht owner w = right plan c ht (JointProgram.sample plan c ht owner w) := by
  obtain ⟨u,hu⟩ := JointProgram.records plan c ht owner w
  unfold left right
  rw [hu]
  exact Prod.ext (JointPlan.rows plan (atRest owner) (coins plan c ht owner w)) rfl

variable [Fintype (Index K t)] [∀ j, Fintype (Side l t K X (Bank plan c l ht) j)]
theorem counts (v : Address l t → PadKey.Block) (a : Rec S B) :
    Fintype.card {x : OtherCoins l t K X (Bank plan c l ht) //
      left plan c ht owner ((StreamGroup.pack (group owner) (read owner X (Bank plan c l ht))).symm (v,x)) = a} =
    Fintype.card {y : Spare l t (law plan c l ht).n //
      right plan c ht (StreamGlobal.factor.symm (v,y)) = a} := by
  apply Fintype.card_congr
  refine JointCount.restrict (aux plan c ht)
    (fun x => left plan c ht owner ((StreamGroup.pack (group owner)
      (read owner X (Bank plan c l ht))).symm (v,x)))
    (fun y => right plan c ht (StreamGlobal.factor.symm (v,y))) ?_ a
  intro x
  exact (point plan c ht owner _).trans (congrArg (right plan c ht)
    (JointProgram.unpack plan c ht owner v x))

end CST2.JointBare
#print axioms CST2.JointBare.point
#print axioms CST2.JointBare.counts
