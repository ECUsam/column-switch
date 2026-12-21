import FlowOwner

/-! Tree and private coordinates do not absorb a frame. Mark both idle
before asking which calls count toward the number of observed streams.
Work requests retain their own domain, disjoint from the three kinds
of stream address. -/
open scoped Classical
noncomputable section
namespace CST2.FlowCodec
open FramedKey GateReceipt JointCodec
set_option maxHeartbeats 2300000
set_option maxRecDepth 10200
variable {P R : Type} {t : ℕ}

def decode (j : J P R t) : Kind P :=
  match j with
  | .inl _ | .inr (.inr none) => .idle
  | _ => JointCodec.decode j

theorem stream (k : K P R) : GateReceipt.stream (decode (FlowOwner.idx (t:=t) k)) :=
  FlowOwner.stream k

theorem stream_iff (j : J P R t) :
    GateReceipt.stream (decode j) ↔ ∃ k, j = FlowOwner.idx k := by
  constructor
  · intro h
    rcases j with i|(⟨c,u⟩|(_|k))
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
    · exact ⟨k,rfl⟩
  · rintro ⟨k,rfl⟩
    exact stream k

theorem kinds (j : J P R t) (h : GateReceipt.stream (decode j)) :
    GateCodec.decode (serial P R t j) = decode j := by
  obtain ⟨k,rfl⟩ := (stream_iff j).mp h
  rfl

theorem gate_iff (j : J P R t) (p : P) : decode j = .gate p ↔ j = gate p := by
  rcases j with i|(cu|(_|k))
  · simp [decode,gate]
  · exact JointCodec.gate_iff _ p
  · simp [decode,gate]
  · exact JointCodec.gate_iff _ p

theorem work_iff (j : J P R t) (c : Digest) (u : Nonce) :
    decode j = .work c u ↔ j = task c u := by
  rcases j with i|(cu|(_|k))
  · simp [decode,task]
  · exact JointCodec.work_iff _ c u
  · simp [decode,task]
  · exact JointCodec.work_iff _ c u

theorem post_iff (j : J P R t) (p : P) (r : Receipt) :
    decode j = .post p r ↔ j = post p r := by
  rcases j with i|(cu|(_|k))
  · simp [decode,post]
  · exact JointCodec.post_iff _ p r
  · simp [decode,post]
  · exact JointCodec.post_iff _ p r

variable (l : Label) (labels : GateTape.Labels P (Ordinary R t))

theorem message (j : J P R t) (h : GateReceipt.stream (decode j)) :
    GateTape.message l labels (serial P R t j) =
      FramedKey.encode l (JointWire.key labels (serial P R t j)) :=
  JointWire.message labels l _ (by rw [kinds j h]; exact h)

variable [Nonempty (K P R)] [DecidableEq (K P R)] {r : WorkNumbers.Profile}
    (X B : Type) (fit : ∀ p, (PadKey.padded l (labels.gate p)).length ≤ t)
    (stage : P → PhaseKeys.StageId r)

def codec : GatePath.Codec P (JointSpace.Y (FlowOwner.owner l labels) X B) :=
  { FlowOwner.codec l labels X B fit stage with
    decode := decode
    gate_iff := gate_iff
    work_iff := work_iff
    post_iff := post_iff }

theorem price (p : P) :
    (codec l labels X B fit stage).rate p = PhaseKeys.tariff (stage p) := rfl

theorem challenge (p : P)
    (u : JointSpace.Y (FlowOwner.owner l labels) X B (JointCodec.gate p)) :
    ((codec l labels X B fit stage).challenge p u).1.val =
      readLE (List.ofFn (JointBlock.head (u.1 (FlowOwner.first l labels fit p)))) :=
  FlowOwner.challenge l labels fit stage p u

theorem work_read (c : Digest) (u : Nonce)
    (x : JointSpace.Y (FlowOwner.owner l labels) X B (task c u)) :
    ((codec l labels X B fit stage).digest c u x).1 = x.2 := rfl

end CST2.FlowCodec
#print axioms CST2.FlowCodec.stream
#print axioms CST2.FlowCodec.stream_iff
#print axioms CST2.FlowCodec.kinds
#print axioms CST2.FlowCodec.gate_iff
#print axioms CST2.FlowCodec.work_iff
#print axioms CST2.FlowCodec.post_iff
#print axioms CST2.FlowCodec.message
#print axioms CST2.FlowCodec.price
#print axioms CST2.FlowCodec.challenge
#print axioms CST2.FlowCodec.work_read
