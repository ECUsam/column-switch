import JointCodec

/-! Canonical key addresses and wire strings for the first-use
condition. Addresses at work and idle slots are never inspected.
Only assignment on the final graph remains to be supplied. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.JointWire
open GateReceipt GatePath FreshOrder FramedKey PermPath JointCodec
set_option maxHeartbeats 1000000
set_option maxRecDepth 7500

variable {P R : Type} (labels : GateTape.Labels P R)

def key : GateCodec.Input P R → Key
  | .inl p => labels.gate p
  | .inr (.inl _) => (.setup,[])
  | .inr (.inr (.inl (p,c,u,d))) =>
    ((labels.gate p).1,(labels.gate p).2 ++ [ReceiptBytes.receipt ⟨c,u,d⟩])
  | .inr (.inr (.inr b)) => labels.ordinary b

theorem message (l : Label) (a : GateCodec.Input P R) (hs : stream (GateCodec.decode a)) :
    GateTape.message l labels a = encode l (key labels a) := by
  rcases a with p|⟨c,u⟩|⟨p,c,u,d⟩|b
  · rfl
  · exact False.elim hs
  · rfl
  · rfl

theorem post_tag (p : P) (r : Receipt) :
    KeySchedule.finalTag (key labels (GateCodec.receiptKey p r)) = 9 := by
  simp [KeySchedule.finalTag,key,GateCodec.receiptKey,ReceiptBytes.receipt]

variable {Q H : Type} [DecidableEq Q] {Y : Q → Type} {t : ℕ}
  (M : Machine Y H) (s : H) (D : Codec P Y) (index : Q ↪ GateCodec.Input P R)
  (x : ∀ j, Y j) (l : Label) (G : Graph)

def addr (i : Fin t) : Key :=
  match M.pick (GateOrder.state M x i.val s) with
  | none => (.setup,[])
  | some k => key labels (index k)

theorem typed (kinds : ∀ k, GateCodec.decode (index k) = D.decode k)
    (hit : ∀ k ∈ keys M x t s, stream (D.decode k) →
      ∃ j z, PermLog.Trace xorRate G z (PadKey.reversePath l (key labels (index k),j))) :
    IssuedKeys.Seen M s D l (GateTape.message l labels ∘ index) x G
      (addr (t:=t) labels M s index x) := by
  intro i hi
  have hslot : stream (slot M s x D i.val) := (mem_filter.mp hi).2
  have valid (k : Q) (hk : fresh M s x i.val k) : stream (D.decode k) := by
    rw [← current M s x D hk]
    exact hslot
  constructor
  · intro k hk
    rw [addr,hk.1]
    exact message labels l (index k) (by rw [kinds]; exact valid k hk)
  · obtain ⟨k,hk⟩ := IssuedKeys.active M s D x i hi
    rw [addr,hk.1]
    exact hit k ((occurs M s x t k).mpr ⟨i.val,i.isLt,hk⟩) (valid k hk)

variable {R₀ X B : Type} {l₀ : Label} [DecidableEq (K P R₀)]
  (owner : StreamFramed.Address l₀ t → K P R₀)
  (first : First owner) (rate : P → ℚ × ℕ)
  (f : GateTape.Labels P (Ordinary R₀ t))
  (machine : Machine (JointSpace.Y owner X B) H)
  (w : ConcreteTrace.executions (JointSpace.Y owner X B))

theorem seen
    (hit : ∀ k ∈ keys machine w t s, stream (JointCodec.decode k) →
      ∃ j z, PermLog.Trace xorRate G z
        (PadKey.reversePath l₀ (key f (serial P R₀ t k),j))) :
    IssuedKeys.Seen machine s (codec owner X B first rate) l₀
      (GateTape.message l₀ f ∘ serial P R₀ t) w G
      (addr (t:=t) f machine s (serial P R₀ t) w) :=
  typed f machine s _ _ w l₀ G (kinds owner X B first rate) hit

end CST2.JointWire
#print axioms CST2.JointWire.message
#print axioms CST2.JointWire.post_tag
#print axioms CST2.JointWire.typed
#print axioms CST2.JointWire.seen
