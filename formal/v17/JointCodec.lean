import JointSpace
import JointBlock

/-! Concrete gate parser on the grouped product. Work requests own
their separate 256-bit factors. A gate takes a little-endian digest
from one specified first block. Tree cells, auxiliary randomness,
and ordinary stream cells are distinct ordinary input indices. -/
open scoped Classical
noncomputable section
namespace CST2.JointCodec
open GateReceipt JointSpace StreamGroup StreamFramed FramedKey
set_option maxHeartbeats 440000
set_option maxRecDepth 8800

abbrev K (P R : Type) := P ⊕ (P × Digest × Nonce × Digest) ⊕ R
abbrev Ordinary (R : Type) (t : ℕ) := Option (Option (Fin t)) ⊕ R
abbrev J (P R : Type) (t : ℕ) := Index (K P R) t

def rename (P R : Type) (t : ℕ) : J P R t ≃ GateCodec.Input P (Ordinary R t) where
  toFun
    | .inl i => .inr (.inr (.inr (.inl (some i))))
    | .inr (.inl cu) => .inr (.inl cu)
    | .inr (.inr none) => .inr (.inr (.inr (.inl none)))
    | .inr (.inr (some (.inl p))) => .inl p
    | .inr (.inr (some (.inr (.inl e)))) => .inr (.inr (.inl e))
    | .inr (.inr (some (.inr (.inr b)))) => .inr (.inr (.inr (.inr b)))
  invFun
    | .inl p => .inr (.inr (some (.inl p)))
    | .inr (.inl cu) => .inr (.inl cu)
    | .inr (.inr (.inl e)) => .inr (.inr (some (.inr (.inl e))))
    | .inr (.inr (.inr (.inl none))) => .inr (.inr none)
    | .inr (.inr (.inr (.inl (some i)))) => .inl i
    | .inr (.inr (.inr (.inr b))) => .inr (.inr (some (.inr (.inr b))))
  left_inv x := by rcases x with i|(cu|(_|(p|e|b))) <;> rfl
  right_inv x := by rcases x with p|cu|e|((_ | i)|b) <;> rfl

def serial (P R : Type) (t : ℕ) : J P R t ↪ GateCodec.Input P (Ordinary R t) :=
  (rename P R t).toEmbedding

variable {P R : Type} {l : Label} {t : ℕ}

def gate (p : P) : J P R t := .inr (.inr (some (.inl p)))
def task (c : Digest) (u : Nonce) : J P R t := .inr (.inl (c,u))
def post (p : P) (r : Receipt) : J P R t :=
  .inr (.inr (some (.inr (.inl (p,r.challenge,r.nonce,r.digest)))))

def decode (k : J P R t) : Kind P := GateCodec.decode (serial P R t k)

theorem gate_iff (k : J P R t) (p : P) :
    decode k = .gate p ↔ k = gate p :=
  by
    rw [decode,GateCodec.parse_gate]
    change serial P R t k = serial P R t (gate p) ↔ _
    exact (serial P R t).injective.eq_iff

theorem work_iff (k : J P R t) (c : Digest) (u : Nonce) :
    decode k = .work c u ↔ k = task c u :=
  by
    rw [decode,GateCodec.parse_work]
    change serial P R t k = serial P R t (task c u) ↔ _
    exact (serial P R t).injective.eq_iff

theorem post_iff (k : J P R t) (p : P) (r : Receipt) :
    decode k = .post p r ↔ k = post p r :=
  by
    rw [decode,GateCodec.parse_post]
    change serial P R t k = serial P R t (post p r) ↔ _
    exact (serial P R t).injective.eq_iff

theorem gate_bytes (labels : GateTape.Labels P (Ordinary R t)) (p : P) :
    GateTape.message l labels (serial P R t (gate p)) = encode l (labels.gate p) := rfl

theorem request_bytes (labels : GateTape.Labels P (Ordinary R t)) (c : Digest) (u : Nonce) :
    GateTape.message l labels (serial P R t (task c u)) = ReceiptBytes.request (c,u) := rfl

theorem post_bytes (labels : GateTape.Labels P (Ordinary R t)) (p : P) (r : Receipt) :
    GateTape.message l labels (serial P R t (post p r)) =
      ReceiptBytes.post l (labels.gate p,r) := rfl

variable (owner : Address l t → K P R) (X B : Type)

abbrev First := ∀ p : P, Cell (group owner) (gate p)

def firstCell (labels : GateTape.Labels P (Ordinary R t))
    (fit : ∀ p, (PadKey.reversePath l (labels.gate p,0)).length ≤ t)
    (own : ∀ p, owner ⟨(labels.gate p,0),fit p⟩ = .inl p) : First owner :=
  fun p => ⟨⟨(labels.gate p,0),fit p⟩,by unfold group; rw [own]; rfl⟩

def size {I : Type} [Fintype I] (i : I) := Fintype.card (JointBlock.Residual i)

theorem positive {I : Type} [Fintype I] (i : I) : 0 < size i := JointBlock.rest_pos i

def block {I : Type} [Fintype I] (i : I) :
    ((I → PadKey.Block) × Unit) ≃ Digest × Fin (size i) := JointBlock.read i

variable [DecidableEq (K P R)] (first : First owner) (rate : P → ℚ × ℕ)

def codec : GatePath.Codec P (Y owner X B) where
  decode := decode
  gate := gate
  work := task
  post := post
  gate_iff := gate_iff
  work_iff := work_iff
  post_iff := post_iff
  rest p := size (first p)
  pos p := positive (first p)
  challenge p := block (first p)
  digest c u := JointSpace.work owner X B (c,u)
  parts := GateCodec.split
  little := GateCodec.little
  rate := rate

theorem kinds (k : J P R t) :
    GateCodec.decode (serial P R t k) = (codec owner X B first rate).decode k := rfl

theorem challenge (p : P) (x : Y owner X B (gate p)) :
    ((codec owner X B first rate).challenge p x).1.val =
      readLE (List.ofFn (JointBlock.head (x.1 (first p)))) :=
  JointBlock.first_bytes (first p) x

theorem work_read (c : Digest) (u : Nonce) (x : Y owner X B (task c u)) :
    ((codec owner X B first rate).digest c u x).1 = x.2 := rfl


end CST2.JointCodec
#print axioms CST2.JointCodec.gate_iff
#print axioms CST2.JointCodec.work_iff
#print axioms CST2.JointCodec.post_iff
#print axioms CST2.JointCodec.kinds
#print axioms CST2.JointCodec.challenge
#print axioms CST2.JointCodec.work_read
#print axioms CST2.JointCodec.gate_bytes
#print axioms CST2.JointCodec.request_bytes
#print axioms CST2.JointCodec.post_bytes
#print axioms CST2.JointCodec.positive
