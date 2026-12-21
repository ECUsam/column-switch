import PhaseDeskRates
import PhaseDeskOps

/-! The state-only parser is causal on the actual ordered history
class. The caller may exhibit any lookup of the key. The selection
is evaluated at its first recorded visit, also for repeated lookups. -/
open scoped Classical
noncomputable section
namespace CST2.PhaseDeskProof
open GatePath GateReceipt PhaseRule PhaseKeys WorkNumbers PhaseDesk PhaseDeskTyped
open PhaseDeskRates PhaseDeskOps
set_option maxHeartbeats 3500000
set_option maxRecDepth 7200

variable {J H P : Type} [DecidableEq J] {Y : J → Type} {r : Profile}
  {M : FreshOrder.Machine Y H} {s : H} {D : Codec P Y} {w w' : ∀ j, Y j}
  {k : J} {t : ℕ} (A : Rates D r) (hr : r ∈ profiles) (parser : Parser H D r)

theorem shared (i : Fin t) (hi : fresh M s w i.val k)
    (same : (GateOrder.history M i.val s).r w w') :
    issuedOp M s D (dispatch D A hr parser) t w k =
      issuedOp M s D (dispatch D A hr parser) t w' k := by
  have ek : FreshOrder.keys M w i.val s = FreshOrder.keys M w' i.val s :=
    congrArg Prod.fst same
  have es : GateOrder.state M w i.val s = GateOrder.state M w' i.val s :=
    congrArg Prod.snd same
  have hi' : fresh M s w' i.val k := by
    unfold fresh
    rw [← ek,← es]
    exact hi
  rw [at_step M s D _ t w k i.isLt hi,at_step M s D _ t w' k i.isLt hi',es]
  rfl

variable {U : Type} [Fintype U] {f : U → Prop} {x : U} {fee : ℚ}

theorem revisit (a : PhaseDeskRead.Access M s D w t k)
    (d : Decoder (Y k) U) (cert : Primitive U r f fee) (price : charge D r k = fee)
    (select : parser k (GateOrder.state M w
      (index M s D w (PhaseDeskRead.use M s D w a)).val s) = some (instruction d cert price))
    (value : accepted d (w k) x) :
    PhaseDeskRead.Read M s D w (dispatch D A hr parser) t k f x := by
  refine ⟨a,d,price.symm ▸ cert,?_,value⟩
  exact parsed D A hr parser M s w (exact_key M s D w (PhaseDeskRead.use M s D w a)) select

theorem plain (i : Fin t) (hi : fresh M s w i.val k) (hk : D.decode k = .ordinary)
    (d : Decoder (Y k) U) (cert : Primitive U r f (beta r))
    (select : parser k (GateOrder.state M w i.val s) =
      some (instruction d cert (ordinary D r hk)))
    (value : accepted d (w k) x) :
    PhaseDeskRead.Read M s D w (dispatch D A hr parser) t k f x :=
  PhaseDeskRates.read D A hr parser M s w hi (.ordinary hk) d
    ((ordinary D r hk).symm ▸ cert) select value

theorem post (i : Fin t) (hi : fresh M s w i.val k) (p : P) (c : Receipt)
    (hk : D.decode k = .post p c)
    (hc : (D.challenge p (w (D.gate p))).1 = c.challenge)
    (hd : (D.digest c.challenge c.nonce (w (D.work c.challenge c.nonce))).1 = c.digest)
    (pass : (low c.digest).val < (D.rate p).2)
    (d : Decoder (Y k) U) (cert : Primitive U r f (tariff (A.stage p)).1)
    (select : parser k (GateOrder.state M w i.val s) =
      some (instruction d cert (gated D A p c hk)))
    (value : accepted d (w k) x) :
    PhaseDeskRead.Read M s D w (dispatch D A hr parser) t k f x :=
  PhaseDeskRates.read D A hr parser M s w hi
    (PhaseDeskRead.receipt M s D w i hi.1 p c hk hc hd pass).kind d
    ((gated D A p c hk).symm ▸ cert) select value

end CST2.PhaseDeskProof
#print axioms CST2.PhaseDeskProof.shared
#print axioms CST2.PhaseDeskProof.revisit
#print axioms CST2.PhaseDeskProof.plain
#print axioms CST2.PhaseDeskProof.post
