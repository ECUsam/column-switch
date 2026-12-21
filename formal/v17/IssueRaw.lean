import IssueTurnList
import IssueHeadKeys
import FlowBatch

/-! Reconstruct the exact original packet with both archive and
supplementary requests. The one finite file position is bound to
its advertised setup. No decoding decision depends on a receipt. -/
open scoped Classical
noncomputable section
namespace CST2.IssueRaw
open TensorProfile GeneratedSetup FlowNeedBase IssueClaim
set_option maxHeartbeats 4300000
set_option maxRecDepth 19500

variable {J : Type} {Q : Supply J} {S B Z F L C : Type}
    [Field F] [Fintype F] [Field L] [Algebra F L] [Fintype L] [Fintype C]
    {a b p : ℕ} {u : Family} {x : World F u}
    (pkt : OpeningFile.Packet S B Z F L C a b p u x)
    (layout : IssueTurnList.Layout pkt.input.tail)

def tests := IssueHeadKeys.tests pkt ++ IssueTurnList.tests layout

theorem count : (tests pkt layout).length =
    2 + (5*pkt.input.count + IssueTurnList.rounds pkt.input.tail + 2) := by
  rw [tests,List.length_append,IssueHeadKeys.length,IssueTurnList.count]

theorem size (two : pkt.input.count = 2) (eight : IssueTurnList.rounds pkt.input.tail = 8) :
    (tests pkt layout).length = 22 := by
  rw [count,eight,two]

theorem reconstruct (paid : Covered Q (tests pkt layout)) :
    ∃ certified : FlowEmit.Packet Q S B Z F L C a b p u x, FlowEmit.emit certified = pkt := by
  obtain ⟨head,tail⟩ := IssueLayout.append paid
  obtain ⟨v,eq⟩ := IssueTurnList.build layout tail
  exact IssueHeadKeys.build pkt head v eq

variable (decode : S → List Bool → B → Option (OpeningFile.Row F a ⊕ Z))

def format : OpeningFile.Format (List Unit) Unit S B Z F L C a b p u where
  items := id
  unpack _ y := if h : x = y then some (h ▸ pkt) else none
  decode := decode

theorem unpack : (format pkt decode).unpack () x = some pkt := by
  simp [format]

theorem elsewhere {y} (ne : y ≠ x) : (format pkt decode).unpack () y = none := by
  simp [format,Ne.symm ne]

theorem made (paid : Covered Q (tests pkt layout)) :
    FlowInsert.Made (format pkt decode) Q () := by
  obtain ⟨v,eq⟩ := reconstruct pkt layout paid
  intro y
  by_cases he : y = x
  · subst y
    exact ⟨some v,by rw [unpack,Option.map_some,eq]⟩
  · exact ⟨none,(elsewhere pkt decode he).symm⟩

end CST2.IssueRaw
#print axioms CST2.IssueRaw.count
#print axioms CST2.IssueRaw.size
#print axioms CST2.IssueRaw.reconstruct
#print axioms CST2.IssueRaw.unpack
#print axioms CST2.IssueRaw.elsewhere
#print axioms CST2.IssueRaw.made
