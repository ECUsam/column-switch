import IssueCall

/-! A post draw first checks the full challenge read from the original
gate block, then the full work digest at the specified nonce. The
threshold is applied to that same digest. Neither check is required
for an ordinary draw. Gate-only keys cannot serve as draws. -/
open scoped Classical
noncomputable section
namespace CST2.IssueGate
open FramedKey JointCodec FlowOwner FlowCore PhaseKeys GateReceipt WorkNumbers IssueCall
set_option maxHeartbeats 3800000
set_option maxRecDepth 18400

variable {P R : Type} {l : Label} {t : ℕ} {r : Profile}
    {labels : GateTape.Labels P (Ordinary R t)} {stage : P → StageId r}

def Valid (p : Probe l labels stage) : Prop :=
  match p.d.k with
  | .inl _ => False
  | .inr (.inl (a,_,_,z)) => (low z).val < (tariff (stage a)).2
  | .inr (.inr _) => True

variable (X B : Type) (fit : ∀ a, (PadKey.padded l (labels.gate a)).length ≤ t)

def frame (a : P) (c : Digest) : Line l labels stage :=
  .frame (.inl a) 0
    ((KeyWords.fits l t (labels.gate a) 0).mp (FlowOwner.fits l labels fit a))
    (fun v => readLE (List.ofFn (JointBlock.head (v 0))) = c.val)

def expand (p : Probe l labels stage) : List (Line l labels stage) :=
  match p.d.k with
  | .inr (.inl (a,c,u,z)) => [frame fit a c,.work c u z,.draw p]
  | _ => [.draw p]

variable (p : Probe l labels stage)

theorem mem : Line.draw p ∈ expand fit p := by
  unfold expand
  split <;> simp

theorem length_post {a : P} {c z : Digest} {u : Nonce}
    (eq : p.d.k = .inr (.inl (a,c,u,z))) : (expand fit p).length = 3 := by
  rw [expand,eq]
  rfl

theorem length_ordinary {b : R} (eq : p.d.k = .inr (.inr b)) :
    (expand fit p).length = 1 := by
  rw [expand,eq]
  rfl

variable [Nonempty (K P R)] [DecidableEq (K P R)]

theorem authorize (L : FlowSupplyLog.Book (Cell l labels X B) (State PC))
    (ok : Valid p)
    (seen : ∀ c ∈ expand fit p, ∃ s y, L (IssueCall.key c) = some (s,y) ∧ Good X B c y) :
    FlowSupply.Auth (FlowCodec.codec l labels X B fit stage) L p.key := by
  unfold Probe.key
  rcases eq : p.d.k with a|⟨a,c,u,z⟩|b
  · rw [Valid,eq] at ok
    exact False.elim ok
  · rw [Valid,eq] at ok
    rw [expand,eq] at seen
    obtain ⟨h,y,entry,challenge⟩ := seen (frame fit a c) (by simp)
    obtain ⟨h',y',work,digest⟩ := seen (.work c u z) (by simp)
    refine FlowSupply.Auth.post a ⟨c,u,z⟩ h h' y y' entry work ?_ digest ok
    apply Fin.ext
    exact (FlowCodec.challenge l labels X B fit stage a y).trans challenge
  · exact .ordinary rfl

end CST2.IssueGate
#print axioms CST2.IssueGate.mem
#print axioms CST2.IssueGate.length_post
#print axioms CST2.IssueGate.length_ordinary
#print axioms CST2.IssueGate.authorize
