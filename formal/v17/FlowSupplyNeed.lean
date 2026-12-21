import FlowSupplyEmit
import FlowNeed

/-! Lift local packet obligations over the actual history. An emitter
may retain earlier returns or return at a cutoff. Each packet keeps
its original algebraic transcript when later receipts are added. -/
open scoped Classical
noncomputable section
namespace CST2.FlowSupplyNeed
open FlowSupplyLog FlowSupply PhaseDeskRates WorkNumbers PathOpening
set_option maxHeartbeats 3800000
set_option maxRecDepth 8200

variable {J H P : Type} [DecidableEq J] {Y : J → Type} {r : Profile}
  (M : FreshOrder.Machine Y H) (s : H) (D : GatePath.Codec P Y)
  (rates : Rates D r) (hr : r ∈ profiles) (parser : Parser H D r)
  {F K C : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K] [Fintype C]
  {a b : ℕ} {o : Transcript F K C a b} {n t : ℕ}

theorem retain (w : ∀ k, Y k) (le : n ≤ t)
    (h : FlowNeed.Need (supply M s w D rates hr parser n) o) :
    FlowNeed.Need (supply M s w D rates hr parser t) o :=
  FlowNeed.mono (FlowSupply.mono M s w D rates hr parser le) h

theorem visits (w : ∀ k, Y k) (le : n ≤ t)
    (h : FlowNeed.Need (supply M s w D rates hr parser n) o) :
    PhaseVisit.Reads M s D (dispatch D rates hr parser) w t o :=
  FlowNeed.compile M s D _ w t o h (FlowSupply.read M s w D rates hr parser le)

variable (Inv : H → Book Y H → Prop) (initial : Inv s (empty Y H))
  (step : ∀ h L, Inv h L → ∀ k, M.pick h = some k → ∀ y : Y k,
      Inv (M.step h k y) (record L k h y))
  (returns : H → Transcript F K C a b → Prop)
  (finish : ∀ h L, Inv h L → ∀ z, returns h z → FlowNeed.Need (fromBook D rates hr parser L) z)

include initial step finish in
theorem returned (w : ∀ k, Y k) (t : ℕ) (h : returns (GateOrder.state M w t s) o) :
    FlowNeed.Need (supply M s w D rates hr parser t) o :=
  FlowSupplyEmit.emit M s D rates hr parser Inv initial step
    (fun a S => ∀ z, returns a z → FlowNeed.Need S z) finish w t o h

include initial step finish in
theorem compile (w : ∀ k, Y k) (le : n ≤ t) (h : returns (GateOrder.state M w n s) o) :
    PhaseVisit.Reads M s D (dispatch D rates hr parser) w t o :=
  visits M s D rates hr parser w le
    (returned M s D rates hr parser Inv initial step returns finish w n h)

end CST2.FlowSupplyNeed
#print axioms CST2.FlowSupplyNeed.retain
#print axioms CST2.FlowSupplyNeed.visits
#print axioms CST2.FlowSupplyNeed.returned
#print axioms CST2.FlowSupplyNeed.compile
