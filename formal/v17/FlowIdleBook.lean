import JointBook
import JointWire

/-! Only stream cells need a serial kind and a witnessed sponge path.
An auxiliary cell may be fresh in the machine and nevertheless idle
in both the stream and work accounts. Its tree cost is kept separately. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.FlowIdleBook
open GateReceipt GatePath FreshOrder FramedKey PermPath
set_option maxHeartbeats 2200000
set_option maxRecDepth 16500

section Wire
variable {P R : Type} (labels : GateTape.Labels P R)
variable {Q H : Type} [DecidableEq Q] {Y : Q → Type} {t : ℕ}
  (M : Machine Y H) (s : H) (D : Codec P Y) (index : Q ↪ GateCodec.Input P R)
  (x : ∀ j, Y j) (l : Label) (G : Graph)

theorem first (kinds : ∀ k, stream (D.decode k) → GateCodec.decode (index k) = D.decode k)
    (hit : ∀ k ∈ keys M x t s, stream (D.decode k) →
      ∃ j z, PermLog.Trace xorRate G z (PadKey.reversePath l (JointWire.key labels (index k),j))) :
    IssuedKeys.Seen M s D l (GateTape.message l labels ∘ index) x G
      (JointWire.addr (t:=t) labels M s index x) := by
  intro i hi
  have hslot : stream (slot M s x D i.val) := (mem_filter.mp hi).2
  have valid (k : Q) (hk : fresh M s x i.val k) : stream (D.decode k) := by
    rw [← current M s x D hk]
    exact hslot
  constructor
  · intro k hk
    rw [JointWire.addr,hk.1]
    have hv := valid k hk
    exact JointWire.message labels l (index k) (by rw [kinds k hv]; exact hv)
  · obtain ⟨k,hk⟩ := IssuedKeys.active M s D x i hi
    rw [JointWire.addr,hk.1]
    exact hit k ((occurs M s x t k).mpr ⟨i.val,i.isLt,hk⟩) (valid k hk)

theorem unused {i : Fin t} {k : Q} (hf : fresh M s x i.val k) (hd : D.decode k = .idle) :
    i ∉ (GateTiming.run M s D t x).keys ∧ i ∉ (GateTiming.run M s D t x).work := by
  have h : slot M s x D i.val = .idle := (current M s x D hf).trans hd
  constructor
  · intro hi
    have hh : stream (slot M s x D i.val) := (mem_filter.mp hi).2
    rw [h] at hh
    exact hh
  · intro hi
    obtain ⟨c,u,he⟩ := (mem_filter.mp hi).2
    change slot M s x D i.val = .work c u at he
    rw [h] at he
    contradiction
end Wire

open ConcreteTrace StreamFramed StreamGroup TreeMachine JointSpace WorkNumbers JointProgram JointLedger
variable {X H S B U K P V : Type} {t : ℕ} {l : Label} {r : Profile}
    [Fintype X] [Nonempty X] [Nonempty U] [DecidableEq K]
    (plan : TreeProgram.Plan (Private X) H S B digest t)
    (c : Other (Private X) digest t → Query U)
    (ht : t ≤ 2^128) (owner : Address l t → K)
    {M : FreshOrder.Machine (Cells plan c ht owner) V} {s : V}
    {D : GatePath.Codec P (Cells plan c ht owner)}

structure Checks (M : FreshOrder.Machine (Cells plan c ht owner) V) (s : V)
    (D : GatePath.Codec P (Cells plan c ht owner)) (r : Profile) where
  hr : r ∈ profiles
  R : Type
  labels : GateTape.Labels P R
  serial : Index K t ↪ GateCodec.Input P R
  kinds : ∀ k, stream (D.decode k) → GateCodec.decode (serial k) = D.decode k
  addr : executions (Cells plan c ht owner) → Fin t → Key
  first : ∀ w, IssuedKeys.Seen M s D l (GateTape.message l labels ∘ serial) w
    (JointProgram.edges plan c ht owner w) (addr w)
  record : TreeSpent.Book (planOn plan c ht owner)
  child : B → Bool → digest
  extra : executions (Cells plan c ht owner) → ℕ
  close : ∀ w, TreeSpent.Closed (planOn plan c ht owner) record (coins plan c ht owner w)
    (GateTiming.run M s D t w).keys (extra w)
  budget : ∀ w, (TreeProgram.machine (planOn plan c ht owner)).m (coins plan c ht owner w) +
    (JointProgram.edges plan c ht owner w).card + extra w + (GateTiming.run M s D t w).work.card ≤ t

end CST2.FlowIdleBook
#print axioms CST2.FlowIdleBook.first
#print axioms CST2.FlowIdleBook.unused
