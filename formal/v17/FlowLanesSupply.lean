import FlowLanesMachine
import FlowSupplyStep
import FlowEmitBase

/-! Authenticate a post receipt from the observed little-endian
challenge prefix, work entry and threshold. A stored, authenticated
stream then yields a typed observation exactly on successful decoding
of the caller's finite prefix. -/
open scoped Classical
noncomputable section
namespace CST2.FlowLanesSupply
open FramedKey JointCodec FlowOwner FlowSupply FlowSupplyLog PhaseDeskRates
open PhaseDeskTyped WorkNumbers FlowEmitBase
set_option maxHeartbeats 3700000
set_option maxRecDepth 13600

variable {P R U W H : Type} {t n a m : ℕ} {r : Profile}
    [Nonempty (K P R)] [DecidableEq (K P R)]
    (l : Label) (labels : GateTape.Labels P (Ordinary R t)) (X B : Type)
    (fit : ∀ p, (PadKey.padded l (labels.gate p)).length ≤ t) (stage : P → PhaseKeys.StageId r)

def rates : Rates (FlowCodec.codec l labels X B fit stage) r where
  stage := stage
  price _ := rfl

variable {L : Book (FlowCore.Cell l labels X B) H}

theorem ordinary (b : R) : Auth (FlowCodec.codec l labels X B fit stage) L (idx (.inr (.inr b))) :=
  FlowSupply.Auth.ordinary rfl

theorem post (p : P) (q : GateReceipt.Receipt)
    (h : n+1 ≤ KeyWords.size l t (wire labels (.inl p)))
    {u v : H} {y : FlowCore.Cell l labels X B (JointCodec.gate p)}
    {z : FlowCore.Cell l labels X B (JointCodec.task q.challenge q.nonce)}
    (seenGate : L (JointCodec.gate p) = some (u,y))
    (seenWork : L (JointCodec.task q.challenge q.nonce) = some (v,z))
    (hc : readLE (List.ofFn (JointBlock.head (FlowOwner.read l labels (.inl p) h y 0))) =
      q.challenge.val)
    (hd : z.2 = q.digest)
    (pass : (GateReceipt.low q.digest).val < (PhaseKeys.tariff (stage p)).2) :
    Auth (FlowCodec.codec l labels X B fit stage) L (JointCodec.post p q) :=
  FlowSupply.Auth.post p q u v y z seenGate seenWork
    (Fin.ext ((FlowLanesRead.challenge l labels X B fit stage p h y).trans hc)) hd pass

variable (hr : r ∈ profiles) (parser : Parser H (FlowCodec.codec l labels X B fit stage) r)
    (k : K P R) (h : n+1 ≤ KeyWords.size l t (wire labels k))
    [Fintype W] [Nonempty W] [Fintype U] (e : PadKey.Block ≃ (Fin m → W))
    (schedule : LimbProduct.Schedule W U) (base : U)
    {f : U → Prop} {s : H} {u : FlowCore.Cell l labels X B (idx k)}
    (ok : Auth (FlowCodec.codec l labels X B fit stage) L (idx k)) (entry : L (idx k) = some (s,u))
    (cert : PhaseRule.Primitive U r f (PhaseKeys.charge (FlowCodec.codec l labels X B fit stage) r (idx k)))
    (sel : parser (idx k) s =
      some (.test (FlowLanesRead.decoder l labels X B k e schedule base) f cert))

def parse (ha : a ≤ (n+1)*m) :
    Option (Slip (fromBook (FlowCodec.codec l labels X B fit stage)
      (rates l labels X B fit stage) hr parser L) f) :=
  match hit : FlowLanesMachine.parse e schedule ha (FlowOwner.read l labels k h u) with
  | none => none
  | some x => some ⟨idx k,x,
      FlowSupplyStep.redeem (FlowCodec.codec l labels X B fit stage)
        (rates l labels X B fit stage) hr parser ok entry
        (FlowLanesRead.decoder l labels X B k e schedule base) cert sel
        (FlowLanesRead.accepted_cut l labels X B k e h u schedule base ha hit)⟩

theorem observed (ha : a ≤ (n+1)*m) :
    (parse l labels X B fit stage hr parser k h e schedule base ok entry cert sel ha).map
      Slip.value = FlowLanesMachine.parse e schedule ha (FlowOwner.read l labels k h u) := by
  unfold parse
  split <;> rename_i hit <;> exact hit.symm

end CST2.FlowLanesSupply
#print axioms CST2.FlowLanesSupply.ordinary
#print axioms CST2.FlowLanesSupply.post
#print axioms CST2.FlowLanesSupply.observed
