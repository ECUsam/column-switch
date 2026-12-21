import FlowSupply

/-! Transition induction for emitters. The step is local in the old
machine state, its receipt book and the answer just obtained. A stop
leaves both components unchanged. The final observation may be an
arbitrary function of the state, including a list of earlier returns. -/
open scoped Classical
noncomputable section
namespace CST2.FlowSupplyEmit
open FlowSupplyLog FlowNeedBase FlowSupply PhaseDeskRates WorkNumbers
set_option maxHeartbeats 3200000
set_option maxRecDepth 7300

variable {J P H : Type} [DecidableEq J] {Y : J → Type} {r : Profile}
    (M : FreshOrder.Machine Y H) (s : H)
    (D : GatePath.Codec P Y) (rates : Rates D r) (hr : r ∈ profiles) (parser : Parser H D r)
    (Inv : H → Book Y H → Prop) (initial : Inv s (empty Y H))
    (step : ∀ h L, Inv h L → ∀ k, M.pick h = some k → ∀ y : Y k,
      Inv (M.step h k y) (record L k h y))

include initial step in
theorem invariant (w : ∀ k, Y k) (t : ℕ) :
    Inv (GateOrder.state M w t s) (book M s w t) := by
  induction t with
  | zero => exact initial
  | succ n ih =>
    rw [advance]
    cases hp : M.pick (GateOrder.state M w n s) with
    | none =>
      have eb : book M s w (n+1) = book M s w n := by simp only [book,hp]
      rw [eb]
      exact ih
    | some k =>
      rw [stored M s w hp]
      exact step _ _ ih k hp (w k)

variable (good : H → Supply J → Prop)

include initial step in
theorem emit (finish : ∀ h L, Inv h L → good h (fromBook D rates hr parser L))
    (w : ∀ k, Y k) (t : ℕ) :
    good (GateOrder.state M w t s) (supply M s w D rates hr parser t) :=
  finish _ _ (invariant M s Inv initial step w t)

include initial step in
theorem halt (finish : ∀ h L, Inv h L → M.pick h = none →
      good h (fromBook D rates hr parser L))
    (w : ∀ k, Y k) (t : ℕ) (done : M.pick (GateOrder.state M w t s) = none) :
    good (GateOrder.state M w t s) (supply M s w D rates hr parser t) :=
  finish _ _ (invariant M s Inv initial step w t) done

include initial step in
theorem earlier (finish : ∀ h L, Inv h L → good h (fromBook D rates hr parser L))
    (promote : ∀ h S S', Extends S S' → good h S → good h S')
    (w : ∀ k, Y k) {n t : ℕ} (le : n ≤ t) :
    good (GateOrder.state M w n s) (supply M s w D rates hr parser t) :=
  promote _ _ _ (mono M s w D rates hr parser le)
    (emit M s D rates hr parser Inv initial step good finish w n)

end CST2.FlowSupplyEmit
#print axioms CST2.FlowSupplyEmit.invariant
#print axioms CST2.FlowSupplyEmit.emit
#print axioms CST2.FlowSupplyEmit.halt
#print axioms CST2.FlowSupplyEmit.earlier
