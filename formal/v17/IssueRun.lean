import IssueCursor

/-! Reaching the output position implies every scheduled comparison
came from its actual first visit. This is a prefix induction, independent
of the supplied opening and of the event to be bounded. -/
open scoped Classical
noncomputable section
namespace CST2.IssueRun
open IssueCursor FlowSupplyReplay
open IssueCall
open FramedKey JointCodec FlowOwner FlowCore FlowDraw PhaseKeys GateReceipt
open FlowSupplyLog WorkNumbers IssueClaim
set_option maxHeartbeats 3600000
set_option maxRecDepth 18400

variable {P R : Type} {l : Label} {t : ℕ} {r : Profile}
    {labels : GateTape.Labels P (Ordinary R t)} {stage : P → StageId r}

variable [Nonempty (K P R)] [DecidableEq (K P R)]
    (xs : List (Line l labels stage)) (X B : Type)

variable (a : ℕ) (uniq : (xs.map key).Nodup)

include uniq in
theorem step {s : State PC} {j : J P R t} {L : memory (l:=l) (labels:=labels) X B}
    (ok : Correct xs X B s L) (pick : (ctrl xs X B a).pick s = some j)
    (y : Cell l labels X B j) :
    L j = none ∧ Correct xs X B ((ctrl xs X B a).step s j y) (record L j s y) := by
  obtain ⟨i,c,eq,get,rfl,op⟩ := fetch xs X B a pick
  obtain ⟨prev,only⟩ := ok i eq
  have fresh : L (key c) = none := by
    by_contra h
    exact new_key xs uniq get (only _ h)
  refine ⟨fresh,?_⟩
  intro m arrive
  change (FlowCore.update X B s (key c) y (instruction (driver (source xs)) a s)).2 = some m at arrive
  rw [op,change_pc,after] at arrive
  split at arrive
  · rename_i good
    obtain rfl := Option.some.inj arrive
    rw [prefix_at xs get]
    constructor
    · intro line hl
      rcases List.mem_append.mp hl with h|h
      · obtain ⟨u,v,entry,pass,asked⟩ := prev _ h
        exact ⟨u,v,keeps L (key c) s y _ _ _ entry,pass,asked⟩
      · obtain rfl := List.mem_singleton.mp h
        refine ⟨s,y,written L _ s y fresh,good,i+1,?_⟩
        rw [eq,IssueCall.advance xs i get]
    · intro k mem
      rw [List.map_append,List.mem_append]
      by_cases same : k = key c
      · exact .inr (by simp [same])
      · apply Or.inl
        apply only
        simpa only [record,ite_eq_left fresh,Function.update_of_ne same] using mem
  · contradiction

include uniq in
theorem run (b : ℕ) {n s L}
    (reach : Reach (ctrl xs X B a) (start (driver (source xs)) a b) n s L) :
    Correct xs X B s L := by
  induction reach with
  | start => exact initial xs X B a b
  | stop _ _ ih => exact ih
  | miss _ pick _ y ih => exact (step xs X B a uniq ih pick y).2
  | @hit n h L j h₀ y _ pick old ih =>
    rw [(step xs X B a uniq ih pick y).1] at old
    contradiction

include uniq in
theorem all (b : ℕ) {n s L}
    (reach : Reach (ctrl xs X B a) (start (driver (source xs)) a b) n s L)
    (done : s.2 = some xs.length) :
    ∀ c ∈ xs, Seen xs X B L c := by
  simpa only [List.take_length] using (run xs X B a uniq b reach _ done).1

end CST2.IssueRun
#print axioms CST2.IssueRun.step
#print axioms CST2.IssueRun.run
#print axioms CST2.IssueRun.all
