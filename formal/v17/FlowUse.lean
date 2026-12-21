import FlowDraw

/-! The narrower supply consists only of words consumed by a first
issued draw, with ordinary or fully checked post-gate authentication.
A longer completion on the same tape is deliberately unavailable. -/
open scoped Classical
noncomputable section
namespace CST2.FlowUse
open FramedKey JointCodec FlowOwner FlowCore WorkNumbers PhaseKeys
open FlowSupplyLog FlowDraw FlowNeedBase FlowEmitBase
set_option maxHeartbeats 4400000
set_option maxRecDepth 19000

variable {P R V U : Type} {l : Label} {t : ℕ} {r : Profile}
    {labels : GateTape.Labels P (Ordinary R t)} {stage : P → StageId r}
    (g : Source l labels stage V U) [Nonempty (K P R)] [DecidableEq (K P R)]
    (X B : Type) (fit : ∀ p, (PadKey.padded l (labels.gate p)).length ≤ t)
    (L : Book (Cell l labels X B) (State V))

def value (d : Draw l labels stage V) (y : Cell l labels X B (idx d.k)) :=
  FlowLanesMachine.parse d.e d.law d.cap (FlowOwner.read l labels d.k d.size y)

inductive Paid : ∀ (_ : J P R t) {T : Type} [Fintype T], (T → Prop) → T → Prop
  | paid (d : Draw l labels stage V) (s : State V) (y : Cell l labels X B (idx d.k))
      (auth : FlowSupply.Auth (FlowCodec.codec l labels X B fit stage) L (idx d.k))
      (entry : L (idx d.k) = some (s,y)) (asked : g.step s.2 = .draw d)
      (x : d.T) (decoded : value X B d y = some x) : Paid (idx d.k) d.test x

def supply : Supply (J P R t) := fun j {_} _ f x => Paid g X B fit L j f x

theorem sound (hr : r ∈ profiles) :
    Extends (supply g X B fit L) (FlowSupply.fromBook (FlowCodec.codec l labels X B fit stage)
      (FlowLanesSupply.rates l labels X B fit stage) hr (parser g X B fit) L) := by
  intro j T i f x ticket
  cases ticket with
  | paid d s y auth entry asked x decoded =>
    exact FlowSupplyStep.redeem _ _ _ _ auth entry
      (FlowLanesRead.decoder l labels X B d.k d.e d.law d.base) d.proof
      (selected g X B fit d s asked)
      (FlowLanesRead.accepted_cut l labels X B d.k d.e d.size y d.law d.base d.cap decoded)

variable (d : Draw l labels stage V) (s : State V) (y : Cell l labels X B (idx d.k))
      (auth : FlowSupply.Auth (FlowCodec.codec l labels X B fit stage) L (idx d.k))
      (entry : L (idx d.k) = some (s,y)) (asked : g.step s.2 = .draw d)

def slip : Option (Slip (supply g X B fit L) d.test) :=
  match h : value X B d y with
  | none => none
  | some x => some ⟨idx d.k,x,Paid.paid d s y auth entry asked x h⟩

theorem used :
    (slip g X B fit L d s y auth entry asked).map Slip.value = value X B d y := by
  unfold slip
  split <;> rename_i h <;> exact h.symm

theorem step (a : ℕ) (can : allowed a s.1 (erase (.draw d))) :
    (machine (driver g) a X B).step s (idx d.k) y =
    (s.1 - ((PadKey.padded l (wire labels d.k)).length + d.n),
      d.next ((slip g X B fit L d s y auth entry asked).map Slip.value)) := by
  rw [used]
  apply FlowLanesMachine.step
  simp only [instruction,driver,asked,ite_eq_left can]
  rfl

end CST2.FlowUse
#print axioms CST2.FlowUse.sound
#print axioms CST2.FlowUse.used
#print axioms CST2.FlowUse.step
