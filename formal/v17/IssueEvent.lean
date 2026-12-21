import IssueConcrete

/-! Eliminate the only result index and the setup cast. In particular
the event still checks the unchanged archive, all additional paths
and exactly the original algebraic input. -/
open scoped Classical
noncomputable section
namespace CST2.IssueEvent
open FramedKey JointCodec FlowOwner GateReceipt IssueCall TensorProfile GeneratedSetup
open IssueRoute ConcreteTrace PathOpening CheckedLog PermPath IssueConcrete
set_option maxHeartbeats 5400000
set_option maxRecDepth 22000

variable {S B Z F L C : Type} {u : Family} {p : ℕ}
    [Field F] [Fintype F] [Field L] [Algebra F L] [Fintype L] [Fintype C]
    {x : World F u} (pkt : OpeningFile.Packet S B Z F L C 5 14 p u x)
    (decode : S → List Bool → B → Option (OpeningFile.Row F 5 ⊕ Z))
    (child : B → Bool → digest) (parse : Graph → Option (World F u))
    (z : End S B (Graph × IssueCall.File))

def failure : Prop :=
  z.context.2 ≠ [] ∧ parse z.context.1 = some x ∧
  OpeningEvent.full (IssueRaw.format pkt decode) child z pkt ∧
  (opening (HeadRead.read pkt.input)).accept ∧ ¬success (HeadRead.read pkt.input)

theorem exact_event :
    OpeningEvent.event (IssueRaw.format pkt decode) parse child z ↔ failure pkt decode child parse z := by
  constructor
  · rintro ⟨y,hy,i,v,dec,rest⟩
    have nonempty : z.context.2 ≠ [] := List.length_pos_iff.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
    have eq : y = x := by
      by_contra h
      have bad := IssueRaw.elsewhere pkt decode h
      change (IssueRaw.format pkt decode).unpack () y = some v at dec
      rw [bad] at dec
      contradiction
    subst y
    change (IssueRaw.format pkt decode).unpack () x = some v at dec
    rw [IssueRaw.unpack] at dec
    obtain rfl := Option.some.inj dec
    exact ⟨nonempty,hy,rest⟩
  · rintro ⟨haveFile,seed,rest⟩
    exact ⟨x,seed,⟨0,List.length_pos_iff.mpr haveFile⟩,pkt,IssueRaw.unpack pkt decode,rest⟩

variable {t n : ℕ} {l : Label} {names : Names t} {q : Routes} {H : Type} [CharP F p]
    (fit : ∀ j, (PadKey.padded l (names.gate j)).length ≤ t)
    (hp : GeneratedSetup.Prime p) (code : BearRun.Numbering F p u)
    (size : n+1 ≤ KeyWords.size l t (wire names IssueRoute.setup))
    (layout : IssueTurnList.Layout pkt.input.tail)
    (h : IssuePrice.Local pkt layout)
    (w : IssuePrice.codecs pkt layout h l names q)
    (plan : TreeProgram.Plan (JointSpace.Private (World F u)) H S B digest t)
    (a b : ℕ)

theorem bound (sep : Function.Injective (taskOf q))
    (pass : ∀ j, (low (q j).digest).val < (IssueProtocol.rate u p j).2)
    (ht : t ≤ 2^128) (hab : a+b ≤ t) (lo : 1 ≤ t) :
    PermBridge.mass t (FlowCertified.Compiled plan (IssueProtocol.stage u p)
      (source (lines fit hp code size pkt layout h w)) a b)
      (failure pkt decode child (BearRun.parse hp (wire names IssueRoute.setup) code l t)) <
      (875020/1000000)*t/WorkBudget.K := by
  have eq := funext fun z => propext
    (exact_event pkt decode child (BearRun.parse hp (wire names IssueRoute.setup) code l t) z)
  rw [← eq]
  exact IssueConcrete.paper fit hp code size pkt layout h w sep pass decode plan a b ht child hab lo

end CST2.IssueEvent
#print axioms CST2.IssueEvent.exact_event
#print axioms CST2.IssueEvent.bound
