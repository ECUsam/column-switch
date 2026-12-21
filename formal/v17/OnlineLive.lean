import OnlineWalk

/-! No fixed branch is selected by the proof of the bound. This
separate completeness result follows every feasible transcript
through the same deterministic adaptive selector. -/
open scoped Classical
noncomputable section
namespace CST2.OnlineLive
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

open OnlineWalk
variable (causal : Causal xs) (i : I)
    (fresh : ((xs i).map IssueCall.key).Nodup)
    (good : ∀ c ∈ xs i, Good X B c (w (IssueCall.key c)))

include causal fresh good in
theorem follow (rest : List (Line l labels stage)) (h : Hist xs) (u : ℕ)
    (rem : (xs i).drop h.length = rest) (can : (rest.map IssueLive.fee).sum ≤ u)
    (ok : fits xs h i) (le : h.length ≤ (xs i).length)
    (registered : ∀ j ∈ OnlineAsk.keys (cmd xs) h, j ∈ ((xs i).take h.length).map IssueCall.key) :
    let final := (state (run xs out X B a) w rest.length (u,h)).2
    final.length = (xs i).length ∧ fits xs final i := by
  induction rest generalizing h u with
  | nil =>
    have len := congrArg List.length rem
    rw [List.length_drop,List.length_nil] at len
    exact ⟨by change h.length = _; omega,ok⟩
  | cons c cs ih =>
    have len := congrArg List.length rem
    rw [List.length_drop,List.length_cons] at len
    have lt : h.length < (xs i).length := by omega
    have cur : (xs i)[h.length] = c := by
      have full := List.take_append_drop h.length (xs i)
      rw [rem] at full
      have e := congrArg (fun l => l[h.length]?) full
      have pre : ((xs i).take h.length).length = h.length := List.length_take_of_le lt.le
      rw [List.getElem?_append_right pre.le,pre,Nat.sub_self,List.getElem?_eq_getElem lt] at e
      exact (Option.some.inj e).symm
    have tail : (xs i).drop (h.length+1) = cs := by
      rw [← List.drop_drop,rem]; rfl
    obtain ⟨s,sel,eq⟩ := ask xs causal ok lt
    rw [cur] at eq
    let e := OnlineWalk.event xs X B w s
    have addrEq : addr (cmd xs s) = IssueCall.key c := by rw [eq,OnlineReplay.strip_key]
    have get : (xs i)[h.length]? = some c := by rw [List.getElem?_eq_getElem lt,cur]
    have entry : addr (cmd xs s) ∉ OnlineAsk.keys (cmd xs) h :=
      fun mem => IssueCursor.new_key _ fresh get (addrEq ▸ registered _ mem)
    have rep : reports (cmd xs e.1) e.2 ((xs i)[h.length]) := by
      rw [cur]
      exact realize X B w (cmd xs s) c eq (good c (cur ▸ List.getElem_mem lt))
    have extend := OnlineFamily.advance xs ok lt e entry rep
    rw [List.map_cons,List.sum_cons] at can
    dsimp only [List.length_cons]
    rw [OnlineWalk.move xs out X B a w h s c u sel eq (by omega)]
    apply ih (e::h) (u-IssueLive.fee c) tail (by omega) extend lt
    intro j hj
    rw [List.length_cons,List.take_succ_eq_append_getElem lt,cur,List.map_append,
      List.map_singleton,List.mem_append]
    rcases List.mem_cons.mp hj with first|old
    · exact .inr (List.mem_singleton.mpr (first.trans addrEq))
    · exact .inl (registered _ old)

include causal fresh good in
theorem complete (u : ℕ) (can : ((xs i).map IssueLive.fee).sum ≤ u) :
    let h := (state (run xs out X B a) w (xs i).length (u,[])).2
    h.length = (xs i).length ∧ fits xs h i :=
  follow xs out X B a w causal i fresh good (xs i) [] u rfl can
    (by intro c hc; contradiction) (Nat.zero_le _) (by intro j hj; contradiction)

end CST2.OnlineLive
#print axioms CST2.OnlineLive.follow
#print axioms CST2.OnlineLive.complete
