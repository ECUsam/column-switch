import IssueHead
import IssueClaim

/-! The head consumes two distinct typed receipts in protocol order.
Both local tariffs are beta. The rule for the second receipt is used
on the branch where the accepted star claim has a valid anchor. -/
open scoped Classical
noncomputable section
namespace CST2.IssueHeadKeys
open Tensor Coordinates CST2.Bind Head
open FlowNeedBase TensorProfile GeneratedSetup PathOpening
open IssueHead IssueClaim PhaseRule
set_option maxHeartbeats 2100000
set_option maxRecDepth 12500

variable {J : Type} {Q : Supply J}
    {S B R F L C : Type} [Field F] [Fintype F]
    [Field L] [Algebra F L] [Fintype L] [Fintype C]
    {a b p : ℕ} {u : Family} {x : World F u}
    (r : OpeningFile.Packet S B R F L C a b p u x)

def tests : List Test :=
  [.mk (Anchor r) r.input.z,.mk (Projection r) r.input.w]

theorem length : (tests r).length = 2 := rfl

theorem keys (h : Covered Q (tests r)) :
    ∃ j k, j ≠ k ∧ Q j (Anchor r) r.input.z ∧ Q k (Projection r) r.input.w := by
  obtain ⟨key,read⟩ := h
  exact ⟨key (0 : Fin 2),key (1 : Fin 2),fun eq => (by decide : (0 : Fin 2) ≠ 1) (key.injective eq),read (0 : Fin 2),read (1 : Fin 2)⟩

theorem build (h : Covered Q (tests r)) (tail : Tail Q r)
    (eq : FlowEmitPath.erase tail = r.input.tail) :
    ∃ q : FlowEmit.Packet Q S B R F L C a b p u x, FlowEmit.emit q = r := by
  obtain ⟨j,k,_,hz,hw⟩ := keys r h
  exact IssueHead.build r ⟨j,hz⟩ ⟨k,hw⟩ tail eq

def priced (p : WorkNumbers.Profile) : Test → Prop
  | @Test.mk T _ test _ => Primitive T p test (WorkNumbers.beta p)

variable (fit : HeadFees.Fits (HeadRead.read r.input) (profile u p))
    (hl : setupOK (HeadRead.read r.input))

include fit hl in
theorem first : priced (profile u p) ((tests r).get (0 : Fin 2)) := IssueHead.anchor r fit hl

include fit hl in
theorem second (ha : (opening (HeadRead.read r.input)).accept) (hz : ¬Anchor r r.input.z) :
    priced (profile u p) ((tests r).get (1 : Fin 2)) :=
  IssueHead.projection r fit hl (of_not_not hz) ha.2.1

include fit hl in
theorem price (ha : (opening (HeadRead.read r.input)).accept)
    (i : Fin (tests r).length) (live : i.val = 1 → ¬Anchor r r.input.z) :
    priced (profile u p) ((tests r).get i) := by
  have hi : i.val < 2 := i.isLt
  by_cases h : i.val = 0
  · have he : i = (0 : Fin 2) := Fin.ext h
    rw [he]
    exact first r fit hl
  · have h₁ : i.val = 1 := by omega
    have he : i = (1 : Fin 2) := Fin.ext h₁
    rw [he]
    exact second r fit hl ha (live h₁)

end CST2.IssueHeadKeys
#print axioms CST2.IssueHeadKeys.length
#print axioms CST2.IssueHeadKeys.keys
#print axioms CST2.IssueHeadKeys.build
#print axioms CST2.IssueHeadKeys.first
#print axioms CST2.IssueHeadKeys.second
#print axioms CST2.IssueHeadKeys.price
