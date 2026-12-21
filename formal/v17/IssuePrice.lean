import IssueAuto
import IssueBear
import IssueRates

/-! A single ordered tariff calculation for both Bear profiles.
The entries at offsets 3, 8 and 12 are derived from the stage map.
The sampler descriptions carry no assumed primitive certificates. -/
open scoped Classical
noncomputable section
namespace CST2.IssuePrice
open IssueRoute GeneratedSetup IssueEndFees IssueAuto
open FramedKey JointCodec FlowOwner GateReceipt IssueCall TensorProfile
open IssueClaim WorkNumbers
set_option maxHeartbeats 3900000
set_option maxRecDepth 19200

theorem schedule (t : ℕ) (u : Family) (p : ℕ) (q : Routes) :
    tariffs t u p q = [beta (profile u p),beta (profile u p)] ++
      IssueRates.fees (profile u p) (StageFees.adjacent (profile u p)) := by
  rw [IssueProtocol.switches]
  simp only [tariffs,IssueRates.fees,List.ofFn_succ,List.ofFn_zero,List.nil_append,
    List.cons_append]
  rfl

variable {t p : ℕ} {l : Label} {names : Names t} {u : Family}
    {S B Z F L C : Type} [Field F] [Fintype F] [Field L] [Algebra F L]
    [Fintype L] [Fintype C] {x : World F u}
    (pkt : OpeningFile.Packet S B Z F L C 5 14 p u x)
    (layout : IssueTurnList.Layout pkt.input.tail)

open Tensor Coordinates CST2.Bind Head PathOpening

structure Local : Prop where
  head : HeadFees.Fits (HeadRead.read pkt.input) (profile u p)
  lists : setupOK (HeadRead.read pkt.input)
  valid : Valid L (IssueHead.rows pkt) pkt.input.Y (profile u p).head.T (7*2^53) pkt.input.z
  star : pkt.input.q pkt.input.star = query F (chi 14 pkt.input.z.2) pkt.input.val
  tail : IssueRates.Fits layout (profile u p) (StageFees.adjacent (profile u p))

variable (checks : Local pkt layout)

include checks in
theorem prices (t : ℕ) (q : Routes) :
    List.Forall₂ (Priced (profile u p)) (IssueRaw.tests pkt layout) (tariffs t u p q) := by
  rw [schedule,IssueRaw.tests]
  apply IssueRates.append _ (IssueRates.prices layout _ _ checks.tail)
  exact .cons (IssueHead.anchor pkt checks.head checks.lists)
    (.cons (IssueHead.projection pkt checks.head checks.lists checks.valid checks.star) .nil)

include checks in
theorem length : (IssueRaw.tests pkt layout).length = 22 := by
  have h := (prices pkt layout checks 0 (fun _ => ⟨0,0,0⟩)).length_eq
  exact h.trans IssueAuto.length

variable {q : Routes}

def codecs (l : Label) (names : Names t) (q : Routes) :=
  ∀ i : Row, IssueAuto.Codec l names (route q i)
    ((IssueRaw.tests pkt layout).get (Fin.cast (length pkt layout checks).symm i))

def table (w : codecs pkt layout checks l names q) :
    IssueBank.Table l names u p q (IssueRaw.tests pkt layout) :=
  IssueAuto.table (length pkt layout checks) w (prices pkt layout checks t q)

end CST2.IssuePrice
#print axioms CST2.IssuePrice.schedule
#print axioms CST2.IssuePrice.prices
#print axioms CST2.IssuePrice.length
