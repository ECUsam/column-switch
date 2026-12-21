import IssueConcrete

/-! An item identifier fixes the opening, its setup, and the typed
draws it claims. An online controller may choose any list of these
identifiers. Decoding an item never consults the execution log. -/
open scoped Classical
noncomputable section
namespace CST2.OnlineMenu
open FramedKey JointCodec FlowOwner FlowCore PhaseKeys GateReceipt
open IssueClaim IssueCall TensorProfile GeneratedSetup
open ConcreteTrace PathOpening CheckedLog PermPath
set_option maxHeartbeats 5500000
set_option maxRecDepth 24000

variable {P R : Type} {t : ℕ}

structure Entry (l : Label) (labels : GateTape.Labels P (Ordinary R t))
    (u : Family) (p : ℕ) (stage : P → StageId (profile u p))
    (S B Z F L C : Type) [Field F] [Fintype F] [Field L] [Algebra F L]
    [Fintype L] [Fintype C] (n m : ℕ) where
  seed : World F u
  pkt : OpeningFile.Packet S B Z F L C n m p u seed
  layout : IssueTurnList.Layout pkt.input.tail
  probes : List (Probe l labels stage)
  order : probes.map Probe.claim = IssueRaw.tests pkt layout
  live : ∀ v ∈ probes, IssueGate.Valid v
  distinct : (probes.map Probe.key).Nodup

variable {I S B Z F L C : Type} {n m p : ℕ} {l : Label}
    {labels : GateTape.Labels P (Ordinary R t)} {u : Family}
    {stage : P → StageId (profile u p)}
    [Field F] [Fintype F] [Field L] [Algebra F L] [Fintype L] [Fintype C]
    (menu : I → Entry l labels u p stage S B Z F L C n m)
    (decode : S → List Bool → B → Option (OpeningFile.Row F n ⊕ Z))

def format : OpeningFile.Format (List I) I S B Z F L C n m p u where
  items := id
  unpack i := (IssueRaw.format (menu i).pkt decode).unpack ()
  decode := decode

theorem made (i : I) {J : Type} {Q : FlowNeedBase.Supply J}
    (paid : Covered Q ((menu i).probes.map Probe.claim)) :
    FlowInsert.Made (format menu decode) Q i := by
  rw [(menu i).order] at paid
  exact IssueRaw.made (menu i).pkt (menu i).layout decode paid

variable (child : B → Bool → digest) (parse : Graph → Option (World F u))
    (z : End S B (Graph × List I))

def failure : Prop :=
  ∃ i ∈ z.context.2, parse z.context.1 = some (menu i).seed ∧
    OpeningEvent.full (format menu decode) child z (menu i).pkt ∧
    (opening (HeadRead.read (menu i).pkt.input)).accept ∧
    ¬success (HeadRead.read (menu i).pkt.input)

theorem exact_event :
    OpeningEvent.event (format menu decode) parse child z ↔ failure menu decode child parse z := by
  constructor
  · rintro ⟨y,hy,j,v,dec,rest⟩
    let i := z.context.2.get j
    change (IssueRaw.format (menu i).pkt decode).unpack () y = some v at dec
    have eq : y = (menu i).seed := by
      by_contra h
      rw [IssueRaw.elsewhere _ _ h] at dec
      contradiction
    subst y
    rw [IssueRaw.unpack] at dec
    obtain rfl := Option.some.inj dec
    exact ⟨i,List.get_mem _ _,hy,rest⟩
  · rintro ⟨i,mem,seed,rest⟩
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp mem
    exact ⟨_,seed,j,_,IssueRaw.unpack _ decode,rest⟩

open IssueRoute
variable {names : Names t} {q : Routes} {x : World F u}
    (pkt : OpeningFile.Packet S B Z F L C 5 14 p u x)
    (layout : IssueTurnList.Layout pkt.input.tail)
    (h : IssuePrice.Local pkt layout)
    (w : IssuePrice.codecs pkt layout h l names q)
    (pass : ∀ j, (low (q j).digest).val < (IssueProtocol.rate u p j).2)

def bear : Entry l names u p (IssueProtocol.stage u p) S B Z F L C 5 14 where
  seed := x
  pkt := pkt
  layout := layout
  probes := IssueBank.list (IssuePrice.table pkt layout h w)
  order := IssueBank.order _
  live := IssueSchedule.live _ pass
  distinct := IssueBank.distinct _

theorem bear_count : (bear pkt layout h w pass).probes.length = 22 := by
  have e := congrArg List.length (bear pkt layout h w pass).order
  rw [List.length_map] at e
  exact e.trans (IssuePrice.length pkt layout h)

end CST2.OnlineMenu
#print axioms CST2.OnlineMenu.made
#print axioms CST2.OnlineMenu.exact_event
#print axioms CST2.OnlineMenu.bear_count
