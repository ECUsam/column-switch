import IssueGate
import IssueCursor
import IssueLayout

/-! Match each successful comparison to its own registered draw,
including the two auxiliary reads needed for a post-work receipt. -/
open scoped Classical
noncomputable section
namespace CST2.IssueProof
open IssueCursor
open IssueCall
open FramedKey JointCodec FlowOwner FlowCore FlowDraw PhaseKeys GateReceipt
open FlowSupplyLog WorkNumbers IssueClaim
set_option maxHeartbeats 3600000
set_option maxRecDepth 18400

variable {P R : Type} {l : Label} {t : ℕ} {r : Profile}
    {labels : GateTape.Labels P (Ordinary R t)} {stage : P → StageId r}

variable [Nonempty (K P R)] [DecidableEq (K P R)]
    (xs : List (Line l labels stage)) (X B : Type)

variable (fit : ∀ p, (PadKey.padded l (labels.gate p)).length ≤ t)
    (L : memory (l:=l) (labels:=labels) X B)
    (p : Probe l labels stage)

theorem paid (valid : IssueGate.Valid p)
    (seen : ∀ c ∈ IssueGate.expand fit p, Seen xs X B L c) :
    Holds (FlowUse.supply (source xs) X B fit L) p.key p.claim := by
  have auth := IssueGate.authorize X B fit p L valid (by
    intro c hc
    obtain ⟨s,y,entry,good,_⟩ := seen c hc
    exact ⟨s,y,entry,good⟩)
  obtain ⟨s,y,entry,good,n,cmd⟩ := seen _ (IssueGate.mem fit p)
  exact FlowUse.Paid.paid (p.run n) s y auth entry cmd p.expected good

theorem cover (ps : List (Probe l labels stage)) (valid : ∀ v ∈ ps, IssueGate.Valid v)
    (uniq : (ps.map Probe.key).Nodup)
    (sub : ps.flatMap (IssueGate.expand fit) ⊆ xs)
    (all : ∀ c ∈ xs, Seen xs X B L c) :
    Covered (FlowUse.supply (source xs) X B fit L) (ps.map Probe.claim) := by
  apply IssueLayout.cover ps Probe.key Probe.claim uniq
  intro v hv
  exact paid xs X B fit L v (valid v hv)
    (fun c hc => all c (sub (List.mem_flatMap.mpr ⟨v,hv,hc⟩)))

end CST2.IssueProof
#print axioms CST2.IssueProof.paid
#print axioms CST2.IssueProof.cover
