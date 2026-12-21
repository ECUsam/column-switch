import TreeSpent
import ConcreteTrace

/-! Derive the Merkle view and registration charge from a tree program,
a split of the existing coordinate family and a ledger of spent tags. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.LedgerView
open ConcreteTrace WorkNumbers FramedKey PermPath

variable {J S B H P : Type} [DecidableEq J] {Y : J → Type}
    {t : ℕ} {r : Profile}

structure Ledger (M : FreshOrder.Machine Y H) (s : H) (D : GatePath.Codec P Y)
    (r : Profile) (t : ℕ) (S B : Type) where
  hr : r ∈ profiles
  l : Label
  R : Type
  labels : GateTape.Labels P R
  serial : J ↪ GateCodec.Input P R
  kinds : ∀ k, GateCodec.decode (serial k) = D.decode k
  addr : executions Y → Fin t → Key
  graph : executions Y → Graph
  first : ∀ w, IssuedKeys.Seen M s D l (GateTape.message l labels ∘ serial) w (graph w) (addr w)
  slot : Option (Fin t) ↪ J
  read : ∀ i, Y (slot i) ≃ digest
  State : Type
  tree : TreeProgram.Plan (TreeSlots.Rest Y slot) State S B digest t
  record : TreeSpent.Book tree
  child : B → Bool → digest
  extra : executions Y → ℕ
  close : ∀ w, TreeSpent.Closed tree record (TreeSlots.iso slot read w)
    (GateTiming.run M s D t w).keys (extra w)
  budget : ∀ w, (TreeProgram.machine tree).m (TreeSlots.iso slot read w) +
    (graph w).card + extra w + (GateTiming.run M s D t w).work.card ≤ t

variable {M : FreshOrder.Machine Y H} {s : H} {D : GatePath.Codec P Y}
  (A : Ledger M s D r t S B)

def tape := TreeSlots.iso A.slot A.read
def lines (w : executions Y) := TreeMachine.lines (TreeProgram.machine A.tree) (tape A w)

theorem roots (w : executions Y) :
    (TreeMachine.rows (TreeProgram.machine A.tree) (tape A w)).length ≤
    (GateTiming.run M s D t w).keys.card + A.extra w :=
  TreeProgram.bound A.tree (tape A w) (TreeSpent.close A.tree A.record _ (A.close w))

variable [∀ j, Fintype (Y j)] [∀ j, Nonempty (Y j)] [Fintype J] [DecidableEq S]
    {fail : Fin t → executions Y → Prop}
    (parsed : ProfileLedger.Parsed M s D fail r)
    {flag : executions Y → Bool} {oracle : OnlineLoss.Exec Bool t 0}
    (h : PermCells.Nodes xorRate flag (fun w => (A.graph w).card) A.graph ∅ oracle univ)

def assemble : Realization M s D fail r S B (TreeSlots.Rest Y A.slot) where
  hr := A.hr
  parsed := parsed
  l := A.l
  R := A.R
  labels := A.labels
  serial := A.serial
  kinds := A.kinds
  addr := A.addr
  graph := A.graph
  first := A.first
  oracle := oracle
  flag := flag
  nodes := h
  trees := TreeProgram.machine A.tree
  iso := tape A
  child := A.child
  extra := A.extra
  roots := roots A
  budget := A.budget

end CST2.LedgerView
#print axioms CST2.LedgerView.roots
