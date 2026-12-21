import FlowEmit

/-! Construct the emitted opening directly from two head receipt
lookups and the independently built tail. The same physical slots
index the Merkle payloads before and after assembly. -/
open scoped Classical
noncomputable section
namespace CST2.IssueHead
open Tensor Lift Coordinates RecordGeometry CST2.Bind Head
open FlowNeedBase TensorProfile GeneratedSetup PathOpening
set_option maxHeartbeats 3600000
set_option maxRecDepth 12600

variable {J : Type} {Q : Supply J}
    {S B R F L C : Type} [Field F] [Fintype F]
    [Field L] [Algebra F L] [Fintype L] [Fintype C]
    {a b p : ℕ} {u : Family} {x : World F u}
    (r : OpeningFile.Packet S B R F L C a b p u x)

abbrev rows :=
  HeadRead.selected (OpeningFile.matrix F u x) r.input.width r.input.addr

def Anchor (z : Word L a × Word L b) : Prop :=
  ¬Valid L (rows r) r.input.Y (profile u p).head.T (7*2^53) z

def Projection (w : Draw L C a) : Prop :=
  w ∈ sampleFailures (rows r) r.input.Y (profile u p).head.T r.input.q₀ r.input.q

abbrev Tail (Q : Supply J) (r : OpeningFile.Packet S B R F L C a b p u x) :=
  FlowEmitPath.Built Q L
    (FinishHead.state (rows r) r.input.Y r.input.q₀ r.input.q r.input.w r.input.addr)
    (profile u p).head.T r.input.count

variable {k j : J}

/-- The keys may differ, and the projections refer to the declarations
of this exact packet. Neither challenge is changed by the builder. -/
def packet (z : Q k (Anchor r) r.input.z) (w : Q j (Projection r) r.input.w)
    (tail : Tail Q r) : FlowEmit.Packet Q S B R F L C a b p u x :=
  ⟨⟨r.input.width,r.input.visible,r.input.addr,r.input.Y,⟨k,r.input.z,z⟩,
    r.input.v,r.input.q₀,r.input.q,⟨j,r.input.w,w⟩,r.input.star,r.input.val,
    r.input.view,r.input.answer,r.input.count,tail⟩,
    ⟨r.archive.tree,r.archive.root,r.archive.body⟩,r.tail⟩

theorem emitted (z : Q k (Anchor r) r.input.z) (w : Q j (Projection r) r.input.w)
    (tail : Tail Q r) (eq : FlowEmitPath.erase tail = r.input.tail) :
    FlowEmit.emit (packet r z w tail) = r :=
  congrArg (fun path =>
    (⟨⟨r.input.width,r.input.visible,r.input.addr,r.input.Y,r.input.z,
      r.input.v,r.input.q₀,r.input.q,r.input.w,r.input.star,r.input.val,
      r.input.view,r.input.answer,r.input.count,path⟩,
      ⟨r.archive.tree,r.archive.root,r.archive.body⟩,r.tail⟩ :
        OpeningFile.Packet S B R F L C a b p u x)) eq

theorem build (z : One Q (Anchor r) r.input.z) (w : One Q (Projection r) r.input.w)
    (tail : Tail Q r) (eq : FlowEmitPath.erase tail = r.input.tail) :
    ∃ q : FlowEmit.Packet Q S B R F L C a b p u x, FlowEmit.emit q = r := by
  obtain ⟨k,hk⟩ := z
  obtain ⟨j,hj⟩ := w
  exact ⟨packet r hk hj tail,emitted r hk hj tail eq⟩

theorem need (z : One Q (Anchor r) r.input.z) (w : One Q (Projection r) r.input.w)
    (tail : Tail Q r) (eq : FlowEmitPath.erase tail = r.input.tail) :
    FlowNeed.Need Q (HeadRead.read r.input) := by
  obtain ⟨q,hq⟩ := build r z w tail eq
  exact FlowEmit.of_eq q hq

theorem anchor (fit : HeadFees.Fits (HeadRead.read r.input) (profile u p))
    (hl : setupOK (HeadRead.read r.input)) :
    PhaseRule.Primitive (Word L a × Word L b) (profile u p) (Anchor r)
      (WorkNumbers.beta (profile u p)) :=
  .anchor (HeadRead.read r.input) (Equiv.refl _) fit hl

theorem projection (fit : HeadFees.Fits (HeadRead.read r.input) (profile u p))
    (hl : setupOK (HeadRead.read r.input))
    (hz : Valid L (rows r) r.input.Y (profile u p).head.T (7*2^53) r.input.z)
    (hq : r.input.q r.input.star = query F (chi b r.input.z.2) r.input.val) :
    PhaseRule.Primitive (Draw L C a) (profile u p) (Projection r)
      (WorkNumbers.beta (profile u p)) :=
  .projection (HeadRead.read r.input) (Equiv.refl _) fit hl hz hq

end CST2.IssueHead
#print axioms CST2.IssueHead.emitted
#print axioms CST2.IssueHead.build
#print axioms CST2.IssueHead.need
#print axioms CST2.IssueHead.anchor
#print axioms CST2.IssueHead.projection
