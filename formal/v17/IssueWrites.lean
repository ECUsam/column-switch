import IssueRun
import IssueProof
import IssueRaw
import FlowCertified

/-! The program writes the original packet after all comparisons.
An empty initial output and the transition invariant prove Writes
without assuming any receipt lookup on an execution. -/
open scoped Classical
noncomputable section
namespace CST2.IssueWrites
open FramedKey JointCodec FlowOwner FlowCore PhaseKeys GateReceipt
open IssueClaim IssueCall IssueCursor TensorProfile GeneratedSetup
open FlowSupplyLog FlowSupplyReplay JointSpace JointProgram ConcreteTrace
set_option maxHeartbeats 5500000
set_option maxRecDepth 24000

variable {P R S B Z F L C : Type} {l : Label} {t n m p : ℕ}
    {u : Family} {labels : GateTape.Labels P (Ordinary R t)}
    [Field F] [Fintype F] [Field L] [Algebra F L] [Fintype L] [Fintype C]
    {stage : P → StageId (profile u p)}
    [Nonempty (K P R)] [DecidableEq (K P R)]
    (fit : ∀ q, (PadKey.padded l (labels.gate q)).length ≤ t)
    {x : World F u} (pkt : OpeningFile.Packet S B Z F L C n m p u x)
    (layout : IssueTurnList.Layout pkt.input.tail)
    (decode : S → List Bool → B → Option (OpeningFile.Row F n ⊕ Z))
    (xs : List (Line l labels stage)) (ps : List (Probe l labels stage))

structure Schedule : Prop where
  order : ps.map Probe.claim = IssueRaw.tests pkt layout
  live : ∀ v ∈ ps, IssueGate.Valid v
  distinct : (ps.map Probe.key).Nodup
  calls : ps.flatMap (IssueGate.expand fit) ⊆ xs
  fresh : (xs.map key).Nodup

variable (spec : Schedule fit pkt layout xs ps)

omit [Nonempty (K P R)] [DecidableEq (K P R)] in
include spec in
theorem nonempty : xs ≠ [] := by
  have len := congrArg List.length spec.order
  rw [List.length_map,IssueRaw.count] at len
  have some : ps ≠ [] := by intro e; rw [e,List.length_nil] at len; omega
  obtain ⟨q,h⟩ := List.exists_mem_of_ne_nil ps some
  have mem := spec.calls (List.mem_flatMap.mpr ⟨q,h,IssueGate.mem fit q⟩)
  exact List.ne_nil_of_mem mem

variable (X A : Type) (a b : ℕ)

include spec in
theorem finish {i s book}
    (reach : Reach (ctrl xs X A a) (start (FlowDraw.driver (source xs)) a b) i s book)
    (done : s.2 = some xs.length) :
    FlowInsert.Made (IssueRaw.format pkt decode)
      (FlowUse.supply (source xs) X A fit book) () := by
  apply IssueRaw.made pkt layout decode
  rw [← spec.order]
  exact IssueProof.cover xs X A fit book ps spec.live spec.distinct spec.calls
    (IssueRun.all xs X A a spec.fresh b reach done)

include spec in
theorem writes :
    FlowInsert.Writes (ctrl xs X A a) (start (FlowDraw.driver (source xs)) a b)
      (fun s => (source xs).output s.2) (IssueRaw.format pkt decode) t
      (FlowUse.supply (source xs) X A fit) where
  initial := by
    have ne := nonempty fit pkt layout xs ps spec
    change FlowInsert.Inserted _ [] ((source xs).output (some 0)) _
    rw [silent xs (by simpa using Ne.symm (List.length_pos_iff.mpr ne).ne')]
    exact FlowInsert.reuse _ (List.Subset.refl [])
  put := by
    intro i lt s book path j pick y yes
    let h := (ctrl xs X A a).step s j y
    have new := (IssueRun.step xs X A a spec.fresh (IssueRun.run xs X A a spec.fresh b path) pick y).1
    have path' : Reach (ctrl xs X A a) (start (FlowDraw.driver (source xs)) a b)
        (i+1) h (record book j s y) := .miss path pick new y
    intro item mem _
    have hmem : item ∈ (source xs).output h.2 := mem
    by_cases out : h.2 = some xs.length
    · cases item
      exact finish fit pkt layout decode xs ps spec X A a b path' out
    · rw [silent xs out] at hmem
      contradiction

end CST2.IssueWrites
#print axioms CST2.IssueWrites.nonempty
#print axioms CST2.IssueWrites.finish
#print axioms CST2.IssueWrites.writes
