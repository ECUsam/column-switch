import FlowSupplyStep
import FlowEmitBase

/-! Packet fields obtained from actual stored answers. A raw key
returns its renamed value. A bounded limb decode returns no slip
on exhaustion. Two successful prefixes yield the same value. -/
open scoped Classical
noncomputable section
namespace CST2.FlowSupplySlip
open FlowSupplyLog FlowSupply PhaseDeskRates WorkNumbers PhaseRule PhaseDeskTyped
open FlowEmitBase
set_option maxHeartbeats 3500000
set_option maxRecDepth 7500

variable {J H P : Type} {Y : J → Type} {r : Profile}
    (D : GatePath.Codec P Y) (rates : Rates D r) (hr : r ∈ profiles)
    (parser : Parser H D r)
    {L : Book Y H} {k : J} {h : H} {y : Y k} {X : Type} [Fintype X]
    {f : X → Prop} (ok : Auth D L k) (entry : L k = some (h,y))
    (cert : Primitive X r f (PhaseKeys.charge D r k))

def raw (e : Y k ≃ X) (sel : parser k h = some (.test (.raw e) f cert)) :
    Slip (fromBook D rates hr parser L) f :=
  ⟨k,e y,FlowSupplyStep.redeem D rates hr parser ok entry (.raw e) cert sel rfl⟩

theorem raw_value (e : Y k ≃ X) (sel : parser k h = some (.test (.raw e) f cert)) :
    (raw D rates hr parser ok entry cert e sel).value = e y := rfl

variable {W : Type} [Fintype W] [Nonempty W] {n : ℕ}
    (e : Y k ≃ (Fin n → W)) (p : LimbProduct.Schedule W X) (base : X)
    (sel : parser k h = some (.test (.words e p base) f cert))

def words {j : ℕ} (hj : j ≤ n) {x : X}
    (hit : LimbSampling.run j (LimbProduct.program p) (LimbCutoff.take hj (e y)) = some x) :
    Slip (fromBook D rates hr parser L) f :=
  ⟨k,x,FlowSupplyStep.redeem D rates hr parser ok entry (.words e p base) cert sel
    ⟨j,hj,hit⟩⟩

def parse {j : ℕ} (hj : j ≤ n) : Option (Slip (fromBook D rates hr parser L) f) :=
  match hit : LimbSampling.run j (LimbProduct.program p) (LimbCutoff.take hj (e y)) with
  | none => none
  | some _ => some (words D rates hr parser ok entry cert e p base sel hj hit)

theorem result {j : ℕ} (hj : j ≤ n) :
    (parse D rates hr parser ok entry cert e p base sel hj).map Slip.value =
      LimbSampling.run j (LimbProduct.program p) (LimbCutoff.take hj (e y)) := by
  unfold parse
  split <;> rename_i hs <;> exact hs.symm

theorem earlier {j m : ℕ} (hj : j ≤ n) (hm : m ≤ n)
    {u v : Slip (fromBook D rates hr parser L) f}
    (hu : parse D rates hr parser ok entry cert e p base sel hj = some u)
    (hv : parse D rates hr parser ok entry cert e p base sel hm = some v) :
    u.value = v.value := by
  have a := result D rates hr parser ok entry cert e p base sel hj
  have b := result D rates hr parser ok entry cert e p base sel hm
  rw [hu,Option.map_some] at a
  rw [hv,Option.map_some] at b
  exact Option.some.inj ((LimbCutoff.extend hj _ _ _ a.symm).symm.trans
    (LimbCutoff.extend hm _ _ _ b.symm))

end CST2.FlowSupplySlip
#print axioms CST2.FlowSupplySlip.raw_value
#print axioms CST2.FlowSupplySlip.result
#print axioms CST2.FlowSupplySlip.earlier
