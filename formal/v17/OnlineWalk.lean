import OnlineFamily

/-! Exact one-step execution of a compatible transcript. The controller
chooses the next question. Only then is the tape consulted. -/
open scoped Classical
noncomputable section
namespace CST2.OnlineWalk
open FramedKey JointCodec FlowOwner FlowCore FlowDraw PhaseKeys GateReceipt
open IssueCall FlowSupplyLog WorkNumbers IssueClaim ConcreteTrace
set_option maxHeartbeats 4900000
set_option maxRecDepth 20000

variable {P R D I : Type} {l : Label} {t : ℕ} {r : Profile}
    {labels : GateTape.Labels P (Ordinary R t)} {stage : P → StageId r}

open OnlineAsk OnlineFamily OnlineRun GateOrder

variable (xs : I → List (Line l labels stage))
    (out : Hist xs → List D) [Nonempty (K P R)] (X B : Type) (a : ℕ)
    (w : ∀ j, Cell l labels X B j)

theorem debit {V : Type} (s : State V) (j : J P R t) (y : Cell l labels X B j)
    (op : Op l labels V) (hp : FlowCore.position op = some j) :
    (FlowCore.update X B s j y op).1 = s.1 - price op := by
  cases op with
  | halt => contradiction
  | tree i f =>
    obtain rfl := (Option.some.inj hp).symm
    rw [FlowCore.update,dite_eq_left rfl]
    rfl
  | work c u f =>
    obtain rfl := (Option.some.inj hp).symm
    rw [FlowCore.update,dite_eq_left rfl]
    rfl
  | frame k n h f =>
    obtain rfl := (Option.some.inj hp).symm
    rw [FlowCore.update,dite_eq_left rfl]
    rfl

omit [Nonempty (K P R)] in
theorem permit {V : Type} (q : Ask l labels stage) (f : Reply q → V) (u : ℕ)
    (c : Line l labels stage) (eq : q = OnlineReplay.strip c) (can : IssueLive.fee c ≤ u) :
    allowed a u (FlowDraw.erase (send q f)) ∧ price (FlowDraw.erase (send q f)) = IssueLive.fee c := by
  subst q
  exact ⟨(OnlineReplay.permit c f a u).mpr can,OnlineReplay.fee c f⟩

theorem realize (q : Ask l labels stage) (c : Line l labels stage) (eq : q = OnlineReplay.strip c)
    (ok : Good X B c (w (IssueCall.key c))) :
    reports q (answer X B q (w (addr q))) c := by
  subst q
  exact OnlineReplay.realized X B w c ok

abbrev run := ctrl (cmd xs) (select xs) out X B a
abbrev event (s : Slot xs) : Event (cmd xs) :=
  ⟨s,answer X B (cmd xs s) (w (addr (cmd xs s)))⟩

theorem move (h : Hist xs) (s : Slot xs) (c : Line l labels stage) (u : ℕ)
    (pick : select xs h = some s) (eq : cmd xs s = OnlineReplay.strip c)
    (can : IssueLive.fee c ≤ u) (n : ℕ) :
    state (run xs out X B a) w (n+1) (u,h) =
      state (run xs out X B a) w n (u-IssueLive.fee c,event xs X B w s :: h) := by
  let g := FlowDraw.driver (OnlineAsk.source (cmd xs) (select xs) out)
  let f : Reply (cmd xs s) → Hist xs := fun x => ⟨s,x⟩ :: h
  let op := FlowDraw.erase (send (cmd xs s) f)
  have cmdEq : g.step h = op := congrArg FlowDraw.erase (issue _ out pick)
  have bound := permit a (cmd xs s) f u c eq can
  have ins : instruction g a (u,h) = op := by
    change (if allowed a u (g.step h) then g.step h else .halt) = _
    rw [cmdEq,ite_eq_left bound.1]
  have pos : (run xs out X B a).pick (u,h) = some (addr (cmd xs s)) := by
    change FlowCore.position (instruction g a (u,h)) = _
    rw [ins]
    exact address (cmd xs s) f
  rw [state,pos]
  apply congrArg (state (run xs out X B a) w n)
  change FlowCore.update X B (u,h) _ _ (instruction g a (u,h)) = _
  rw [ins]
  refine Prod.ext ?_ (respond X B (cmd xs s) f (u,h) _)
  rw [debit X B _ _ _ op (address (cmd xs s) f)]
  exact congrArg (fun z => u-z) bound.2

end CST2.OnlineWalk
#print axioms CST2.OnlineWalk.debit
#print axioms CST2.OnlineWalk.permit
#print axioms CST2.OnlineWalk.realize
#print axioms CST2.OnlineWalk.move
