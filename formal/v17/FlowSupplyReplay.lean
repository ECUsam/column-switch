import FlowSupplyEmit

/-! Exact local transition rules. New answers are arbitrary. A cache
hit can only return the answer already recorded. A halt pads the
remaining steps without emitting any additional receipt. -/
open scoped Classical
noncomputable section
namespace CST2.FlowSupplyReplay
open FlowSupplyLog FlowNeedBase FlowSupply PhaseDeskRates WorkNumbers
set_option maxHeartbeats 3500000
set_option maxRecDepth 7200

variable {J H P : Type} [DecidableEq J] {Y : J → Type} {r : Profile}
    (M : FreshOrder.Machine Y H) (s : H)

inductive Reach (M : FreshOrder.Machine Y H) (s : H) : ℕ → H → Book Y H → Prop
  | start : Reach M s 0 s (empty Y H)
  | stop {n h L} (past : Reach M s n h L) (done : M.pick h = none) :
      Reach M s (n+1) h L
  | miss {n h L k} (past : Reach M s n h L) (pick : M.pick h = some k)
      (new : L k = none) (y : Y k) :
      Reach M s (n+1) (M.step h k y) (record L k h y)
  | hit {n h L k h₀ y} (past : Reach M s n h L) (pick : M.pick h = some k)
      (stored : L k = some (h₀,y)) : Reach M s (n+1) (M.step h k y) L

theorem reachable (w : ∀ j, Y j) (t : ℕ) :
    Reach M s t (GateOrder.state M w t s) (book M s w t) := by
  induction t with
  | zero => exact .start
  | succ n ih =>
    rw [advance]
    cases hp : M.pick (GateOrder.state M w n s) with
    | none =>
      have eb : book M s w (n+1) = book M s w n := by simp only [book,hp]
      rw [eb]
      exact .stop ih hp
    | some k =>
      rw [stored M s w hp]
      cases he : book M s w n k with
      | none => exact .miss ih hp he (w k)
      | some d =>
        obtain ⟨h,y⟩ := d
        obtain ⟨_,_,_,_,rfl⟩ := visit M s w he
        rw [revisit _ _ _ _ (by rw [he]; exact Option.some_ne_none _)]
        exact .hit ih hp he

variable (D : GatePath.Codec P Y) (rates : Rates D r) (hr : r ∈ profiles) (parser : Parser H D r)
    (Inv : H → Book Y H → Prop) (initial : Inv s (empty Y H))
    (miss : ∀ h L, Inv h L → ∀ k, M.pick h = some k → L k = none →
      ∀ y : Y k, Inv (M.step h k y) (record L k h y))
    (hit : ∀ h L, Inv h L → ∀ k, M.pick h = some k → ∀ h₀ y, L k = some (h₀,y) →
      Inv (M.step h k y) L)

include initial miss hit in
theorem verified {t h L} (path : Reach M s t h L) : Inv h L := by
  induction path with
  | start => exact initial
  | stop _ _ ih => exact ih
  | miss _ pick new y ih => exact miss _ _ ih _ pick new y
  | hit _ pick old ih => exact hit _ _ ih _ pick _ _ old

include initial miss hit in
theorem emit (good : H → Supply J → Prop)
    (finish : ∀ h L, Inv h L → good h (fromBook D rates hr parser L))
    (w : ∀ k, Y k) (t : ℕ) :
    good (GateOrder.state M w t s) (supply M s w D rates hr parser t) :=
  finish _ _ (verified M s Inv initial miss hit (reachable M s w t))

end CST2.FlowSupplyReplay
#print axioms CST2.FlowSupplyReplay.reachable
#print axioms CST2.FlowSupplyReplay.verified
#print axioms CST2.FlowSupplyReplay.emit
