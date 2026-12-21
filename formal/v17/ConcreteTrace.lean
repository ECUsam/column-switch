import ProfileLedger
import IssuedKeys
import OnlineExtraction
import TreeMachine

/-! Combine the two orders without a supplied stream log. First-use
slots come from the adaptive machine, tree history from ask/emit and
the permutation count from the graph at each leaf. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.ConcreteTrace
open FramedKey PermPath WorkNumbers OnlineLoss OnlineExtraction
set_option maxHeartbeats 3000000
set_option maxRecDepth 7800

variable {J P H S B X : Type} [DecidableEq J] [Fintype J] [DecidableEq S]
  {Y : J → Type} [∀ j, Fintype (Y j)] [∀ j, Nonempty (Y j)] {t : ℕ} {r : Profile}

abbrev executions (Y : J → Type) := ∀ j, Y j
abbrev digest := GateReceipt.Digest

/-- These data describe local laws and identities of two executions.
The report at a real-only leaf is unrestricted. -/
structure Realization (M : FreshOrder.Machine Y H) (s : H) (D : GatePath.Codec P Y)
    (fail : Fin t → executions Y → Prop) (r : Profile)
    (S B X : Type) where
  hr : r ∈ profiles
  parsed : ProfileLedger.Parsed M s D fail r
  l : Label
  R : Type
  labels : GateTape.Labels P R
  serial : J ↪ GateCodec.Input P R
  kinds : ∀ k, GateCodec.decode (serial k) = D.decode k
  addr : executions Y → Fin t → Key
  graph : executions Y → Graph
  first : ∀ w, IssuedKeys.Seen M s D l (GateTape.message l labels ∘ serial) w (graph w) (addr w)
  oracle : Exec Bool t 0
  flag : executions Y → Bool
  nodes : PermCells.Nodes xorRate flag (fun w => (graph w).card) graph ∅ oracle univ
  trees : TreeMachine.Machine X S B digest t
  iso : executions Y ≃ TreeMachine.Tape X digest t
  child : B → Bool → digest
  extra : executions Y → ℕ
  roots : ∀ w, (TreeMachine.rows trees (iso w)).length ≤
    (GateTiming.run M s D t w).keys.card + extra w
  budget : ∀ w, trees.m (iso w) + (graph w).card + extra w +
    (GateTiming.run M s D t w).work.card ≤ t

variable {M : FreshOrder.Machine Y H} {s : H} {D : GatePath.Codec P Y}
  {fail : Fin t → executions Y → Prop} (A : Realization M s D fail r S B X)

def log := GateAssemble.ledger M s D fail A.hr (ProfileLedger.cover M s D fail A.hr A.parsed)

omit [DecidableEq S] in
theorem count (w : executions Y) : ((log A).path w).keys.card ≤ (A.graph w).card := by
  have h := PermCells.final_log A.nodes (mem_univ w)
  exact IssuedKeys.count M s D A.l _ w (A.graph w) (A.addr w)
    ((GateTape.message_inj A.l A.labels).comp A.serial.injective) (A.first w) h.1

def registration : StreamCausal.Data S B digest (TreeMachine.Other X digest t) (log A) :=
  TreeMachine.data A.trees A.iso (log A) A.child (fun w => (A.graph w).card) A.extra
    (Fintype.card_fin _) A.roots (count A) A.budget

variable {I V F K C : Type} [Fintype X] [Field F] [Field K] [Algebra F K]
  [Fintype F] [Fintype K] [Fintype C] {a b : ℕ}
  (tr : executions Y → I → PathOpening.Transcript F K C a b)
  (occurs : executions Y → I → Prop) (routing : Routing tr occurs t)
  (W : Realization M s D (invoice tr occurs routing) r S B X)
  (decode : S → List Bool → B → Option V)
  (asks : executions Y → I → S → digest → List Bool → B → V → Prop)

/-- Transfer the extraction statement to the actual unused-output law.
Missing code and parser proofs are explicit at this interface. -/
theorem extraction (ht : 1 ≤ t) (htK : t ≤ 2^128)
    (output : W.flag = report tr occurs (log W) (registration W) decode asks)
    (setup : executions Y → Prop) (hs : ProductAverage.prob setup ≤ r.setup)
    (hl : ∀ w i, ¬setup w → occurs w i →
      StreamExtraction.agree (log W) (registration W) decode asks w i →
      PathOpening.setupOK (tr w i)) :
    realProb W.oracle (fun y => y = true) < (875020/1000000)*t/WorkBudget.K := by
  have h := PermCells.certify W.nodes
  rw [output] at h
  exact OnlineExtraction.paper (OnlineExtraction.real tr occurs (log W) (registration W)
    decode asks routing rfl W.oracle h setup W.hr ht htK hs hl)

end CST2.ConcreteTrace
#print axioms CST2.ConcreteTrace.count
#print axioms CST2.ConcreteTrace.extraction
