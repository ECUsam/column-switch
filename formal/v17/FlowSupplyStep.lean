import FlowSupply

/-! Local ticket constructors. In particular a key first seen out of
protocol order can become usable after the actual gate and work
records have arrived. Its decoder and answer remain those of its
original visit, including when a lookup is repeated. -/
open scoped Classical
noncomputable section
namespace CST2.FlowSupplyStep
open FlowSupplyLog FlowNeedBase FlowSupply PhaseDeskRates WorkNumbers PhaseDeskTyped
open PhaseRule PhaseKeys
set_option maxHeartbeats 3400000
set_option maxRecDepth 7200

variable {J H P : Type} {Y : J → Type} {r : Profile}
    (D : GatePath.Codec P Y) (rates : Rates D r) (hr : r ∈ profiles)
    (parser : Parser H D r)
    {L : Book Y H} {k : J} {h : H} {y : Y k} {X : Type} [Fintype X]
    {f : X → Prop} {x : X}

theorem redeem (ok : Auth D L k) (entry : L k = some (h,y))
    (d : Decoder (Y k) X) (cert : Primitive X r f (charge D r k))
    (sel : parser k h = some (.test d f cert)) (hit : accepted d y x) :
    fromBook D rates hr parser L k f x :=
  ⟨ok,h,y,entry,d,cert,by simp only [FlowSupply.code,sel,Option.getD_some],hit⟩

theorem authenticate (p : P) (c : GateReceipt.Receipt)
    (hk : D.decode k = .post p c)
    {u v : H} {a : Y (D.gate p)} {b : Y (D.work c.challenge c.nonce)}
    (gate : L (D.gate p) = some (u,a))
    (work : L (D.work c.challenge c.nonce) = some (v,b))
    (hc : (D.challenge p a).1 = c.challenge)
    (hd : (D.digest c.challenge c.nonce b).1 = c.digest)
    (pass : (GateReceipt.low c.digest).val < (D.rate p).2) : Auth D L k := by
  rw [(D.post_iff _ _ _).mp hk]
  exact .post p c u v a b gate work hc hd pass

variable [DecidableEq J]

theorem extend (k : J) (h : H) (y : Y k) :
    Extends (fromBook D rates hr parser L) (fromBook D rates hr parser (record L k h y)) :=
  increase D rates hr parser (keeps L k h y)

theorem replay (old : L k ≠ none) (h : H) (y : Y k) :
    fromBook D rates hr parser (record L k h y) = fromBook D rates hr parser L := by
  rw [revisit L k h y old]

theorem start (new : L k = none) (ok : Auth D L k)
    (d : Decoder (Y k) X) (cert : Primitive X r f (charge D r k))
    (sel : parser k h = some (.test d f cert)) (hit : accepted d y x) :
    fromBook D rates hr parser (record L k h y) k f x :=
  redeem D rates hr parser (preserve D (keeps L k h y) ok)
    (written L k h y new) d cert sel hit

theorem plain (new : L k = none) (hk : D.decode k = .ordinary)
    (d : Decoder (Y k) X) (cert : Primitive X r f (beta r))
    (sel : parser k h = some (PhaseDeskOps.instruction d cert (ordinary D r hk)))
    (hit : accepted d y x) :
    fromBook D rates hr parser (record L k h y) k f x :=
  start D rates hr parser new (.ordinary hk) d
    ((ordinary D r hk).symm ▸ cert) sel hit

theorem post (new : L k = none) (p : P) (c : GateReceipt.Receipt)
    (hk : D.decode k = .post p c)
    {u v : H} {a : Y (D.gate p)} {b : Y (D.work c.challenge c.nonce)}
    (gate : L (D.gate p) = some (u,a))
    (work : L (D.work c.challenge c.nonce) = some (v,b))
    (hc : (D.challenge p a).1 = c.challenge)
    (hd : (D.digest c.challenge c.nonce b).1 = c.digest)
    (pass : (GateReceipt.low c.digest).val < (D.rate p).2)
    (d : Decoder (Y k) X) (cert : Primitive X r f (tariff (rates.stage p)).1)
    (sel : parser k h = some (PhaseDeskOps.instruction d cert (gated D rates p c hk)))
    (hit : accepted d y x) :
    fromBook D rates hr parser (record L k h y) k f x :=
  start D rates hr parser new
    (authenticate D p c hk gate work hc hd pass) d
    ((gated D rates p c hk).symm ▸ cert) sel hit

end CST2.FlowSupplyStep
#print axioms CST2.FlowSupplyStep.redeem
#print axioms CST2.FlowSupplyStep.authenticate
#print axioms CST2.FlowSupplyStep.extend
#print axioms CST2.FlowSupplyStep.replay
#print axioms CST2.FlowSupplyStep.start
#print axioms CST2.FlowSupplyStep.plain
#print axioms CST2.FlowSupplyStep.post
