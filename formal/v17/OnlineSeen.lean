import OnlineAsk

/-! A recorded observation includes the parser of the first request.
An arbitrary continuation may branch on the reply. -/
open scoped Classical
noncomputable section
namespace CST2.OnlineSeen
open FramedKey JointCodec FlowOwner FlowCore FlowDraw PhaseKeys GateReceipt
open IssueCall FlowSupplyLog WorkNumbers IssueClaim ConcreteTrace
set_option maxHeartbeats 4900000
set_option maxRecDepth 20000

variable {P R D I : Type} {l : Label} {t : ℕ} {r : Profile}
    {labels : GateTape.Labels P (Ordinary R t)} {stage : P → StageId r}

open OnlineAsk

variable {V U : Type} (g : Source l labels stage V U) [Nonempty (K P R)]
    (X B : Type) (L : Book (Cell l labels X B) (State V))

def Selected (s : State V) : Line l labels stage → Prop
  | .draw p => ∃ f : Option p.d.T → V, g.step s.2 = .draw (resume p.d f)
  | _ => True

def Seen (c : Line l labels stage) : Prop :=
  ∃ s y, L (IssueCall.key c) = some (s,y) ∧ Good X B c y ∧ Selected g s c

theorem preserve {L' : Book (Cell l labels X B) (State V)} (later : Keeps L L')
    {c : Line l labels stage} (he : Seen g X B L c) : Seen g X B L' c := by
  obtain ⟨s,y,entry,ok,asked⟩ := he
  exact ⟨s,y,later _ _ _ entry,ok,asked⟩

theorem observe (s : State V) (q : Ask l labels stage) (f : Reply q → V)
    (y : Cell l labels X B (addr q))
    (entry : L (addr q) = some (s,y)) (asked : g.step s.2 = send q f)
    {c : Line l labels stage} (h : reports q (answer X B q y) c) :
    Seen g X B L c := by
  cases q with
  | tree => contradiction
  | work d u => subst c; exact ⟨s,y,entry,rfl,trivial⟩
  | draw d =>
    obtain ⟨v,eq,rfl⟩ := h
    exact ⟨s,y,entry,eq,f,asked⟩
  | frame k n size =>
    obtain ⟨p,rfl,hp⟩ := h
    exact ⟨s,y,entry,hp,trivial⟩

variable [DecidableEq (K P R)] (fit : ∀ p, (PadKey.padded l (labels.gate p)).length ≤ t)
    (p : Probe l labels stage)

theorem authorize (ok : IssueGate.Valid p)
    (seen : ∀ c ∈ IssueGate.expand fit p, Seen g X B L c) :
    FlowSupply.Auth (FlowCodec.codec l labels X B fit stage) L p.key := by
  unfold Probe.key
  rcases eq : p.d.k with a|⟨a,c,u,z⟩|b
  · rw [IssueGate.Valid,eq] at ok
    exact False.elim ok
  · rw [IssueGate.Valid,eq] at ok
    rw [IssueGate.expand,eq] at seen
    obtain ⟨h,y,entry,challenge,_⟩ := seen (IssueGate.frame fit a c) (by simp)
    obtain ⟨h',y',work,digest,_⟩ := seen (.work c u z) (by simp)
    refine FlowSupply.Auth.post a ⟨c,u,z⟩ h h' y y' entry work ?_ digest ok
    apply Fin.ext
    exact (FlowCodec.challenge l labels X B fit stage a y).trans challenge
  · exact .ordinary rfl

theorem paid (valid : IssueGate.Valid p)
    (seen : ∀ c ∈ IssueGate.expand fit p, Seen g X B L c) :
    Holds (FlowUse.supply g X B fit L) p.key p.claim := by
  have auth := authorize g X B L fit p valid seen
  obtain ⟨s,y,entry,good,f,cmd⟩ := seen _ (IssueGate.mem fit p)
  exact FlowUse.Paid.paid (resume p.d f) s y auth entry cmd p.expected good

end CST2.OnlineSeen
#print axioms CST2.OnlineSeen.preserve
#print axioms CST2.OnlineSeen.observe
#print axioms CST2.OnlineSeen.authorize
#print axioms CST2.OnlineSeen.paid
