import OnlineReplay
import OnlineRun

/-! On the same tape and budget, the length chooser records the
realized history. Testing the entire log for the original comparisons
recovers the old success marker, including cutoff and exhaustion.
The new controller need not stop at the first mismatch. -/
open scoped Classical
noncomputable section
namespace CST2.OnlineEmbed
open FramedKey JointCodec FlowOwner FlowCore FlowDraw PhaseKeys GateReceipt WorkNumbers
open IssueCall OnlineAsk OnlineReplay
set_option maxHeartbeats 4900000
set_option maxRecDepth 22000

variable {P R I : Type} {l : Label} {t : ℕ} {r : Profile}
    {labels : GateTape.Labels P (Ordinary R t)} {stage : P → StageId r}
    (xs : List (Line l labels stage)) (out : Log (ops xs) → List I)
    [Nonempty (K P R)] (X B : Type) (a : ℕ) (w : ∀ j, Cell l labels X B j)

abbrev ctrl := OnlineRun.ctrl (ops xs) (choose xs) out X B a
abbrev drv := driver (OnlineAsk.source (ops xs) (choose xs) out)

theorem debit {V : Type} (s : State V) (j : J P R t) (y : Cell l labels X B j)
    (op : Op l labels V) (pos : FlowCore.position op = some j) :
    (FlowCore.update X B s j y op).1 = s.1 - price op := by
  cases op with
  | halt => contradiction
  | tree i f =>
    obtain rfl := Option.some.inj pos
    rw [FlowCore.update,dite_eq_left rfl]
    rfl
  | frame k n h f =>
    obtain rfl := Option.some.inj pos
    rw [FlowCore.update,dite_eq_left rfl]
    rfl
  | work d u f =>
    obtain rfl := Option.some.inj pos
    rw [FlowCore.update,dite_eq_left rfl]
    rfl

theorem stopped (n : ℕ) (s : State (Log (ops xs)))
    (h : instruction (drv xs out) a s = .halt) :
    GateOrder.state (ctrl xs out X B a) w n s = s := by
  cases n with
  | zero => rfl
  | succ n => rw [GateOrder.state,stops _ _ _ _ _ h]

theorem finished (n u : ℕ) :
    GateOrder.state (ctrl xs out X B a) w n (u,hist xs X B w xs.length) =
      (u,hist xs X B w xs.length) := by
  apply stopped
  have done : (drv xs out).step (hist xs X B w xs.length) = .halt := by
    simp only [drv,driver,OnlineAsk.source,OnlineAsk.next,OnlineReplay.halt,FlowDraw.erase]
  simp only [instruction,done,ite_self]

theorem fetch (u : ℕ) {i : ℕ} (lt : i < xs.length) :
    instruction (drv xs out) a (u,hist xs X B w i) =
      if IssueLive.fee xs[i] ≤ u then
        erase (send (ops xs ⟨i,lt⟩) (fun x => ⟨⟨i,lt⟩,x⟩ :: hist xs X B w i))
      else .halt := by
  let j : Fin xs.length := ⟨i,lt⟩
  let f : Reply (ops xs j) → Log (ops xs) := fun x => ⟨j,x⟩ :: hist xs X B w i
  have sel : (drv xs out).step (hist xs X B w i) = erase (send (ops xs j) f) :=
    congrArg FlowDraw.erase (issue (ops xs) out (pick xs X B w lt))
  simp only [instruction,sel]
  have ok : allowed a u (erase (send (ops xs j) f)) ↔ IssueLive.fee xs[i] ≤ u :=
    permit xs[i] f a u
  by_cases h : IssueLive.fee xs[i] ≤ u
  · rw [ite_eq_left (ok.mpr h),ite_eq_left h]
  · rw [ite_eq_right (mt ok.mp h),ite_eq_right h]

theorem move (n u : ℕ) {i : ℕ} (lt : i < xs.length) (can : IssueLive.fee xs[i] ≤ u) :
    GateOrder.state (ctrl xs out X B a) w (n+1) (u,hist xs X B w i) =
    GateOrder.state (ctrl xs out X B a) w n (u - IssueLive.fee xs[i],hist xs X B w (i+1)) := by
  let j : Fin xs.length := ⟨i,lt⟩
  let s : State (Log (ops xs)) := (u,hist xs X B w i)
  let f : Reply (ops xs j) → Log (ops xs) := fun x => ⟨j,x⟩ :: s.2
  have cmd : instruction (drv xs out) a s = erase (send (ops xs j) f) :=
    (fetch xs out X B a w u lt).trans (ite_eq_left can)
  have pos : FlowCore.position (instruction (drv xs out) a s) = some (addr (ops xs j)) := by
    rw [cmd,address]
  have hp : (ctrl xs out X B a).pick s = some (addr (ops xs j)) := pos
  rw [GateOrder.state,hp,OnlineReplay.advance xs X B w lt]
  apply congrArg (GateOrder.state (ctrl xs out X B a) w n)
  refine Prod.ext ?_ (OnlineRun.update (ops xs) (choose xs) out X B a cmd _)
  exact (debit X B s _ (w _) _ pos).trans (by rw [cmd]; exact congrArg (u - ·) (fee xs[i] f))

theorem proceed (pre rest : List (Line l labels stage)) (n u : ℕ) (join : xs = pre ++ rest) :
    let h := (GateOrder.state (ctrl xs out X B a) w n (u,hist xs X B w pre.length)).2
    (h.length = xs.length ↔ rest.length ≤ n ∧ (rest.map IssueLive.fee).sum ≤ u) ∧
    (h.length = xs.length → h = hist xs X B w xs.length) := by
  induction rest generalizing pre n u with
  | nil =>
    rw [List.append_nil] at join
    subst pre
    simp only [finished,OnlineReplay.length xs X B w le_rfl]
    simp
  | cons c cs ih =>
    have lt : pre.length < xs.length := by rw [join,List.length_append,List.length_cons]; omega
    have get : xs[pre.length] = c := by
      have atI : xs[pre.length]? = some c := by
        rw [join,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
        rfl
      exact Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans atI)
    cases n with
    | zero =>
      simp [GateOrder.state,OnlineReplay.length xs X B w lt.le,lt.ne]
    | succ n =>
      by_cases can : IssueLive.fee c ≤ u
      · have step := move xs out X B a w n u lt (by rw [get]; exact can)
        rw [get] at step
        have next := ih (pre ++ [c]) n (u-IssueLive.fee c) (by rw [List.append_assoc]; exact join)
        rw [List.length_append,List.length_singleton] at next
        have pay : (cs.map IssueLive.fee).sum ≤ u - IssueLive.fee c ↔
            IssueLive.fee c + (cs.map IssueLive.fee).sum ≤ u := by omega
        rw [pay] at next
        simpa only [step,List.length_cons,Nat.succ_le_succ_iff,List.map_cons,List.sum_cons] using next
      · have halt := (fetch xs out X B a w u lt).trans (ite_eq_right (by rw [get]; exact can))
        have short : ¬ IssueLive.fee c + (cs.map IssueLive.fee).sum ≤ u := by omega
        simp [stopped xs out X B a w _ _ halt,OnlineReplay.length xs X B w lt.le,lt.ne,short]

theorem history (n u : ℕ) (ticks : xs.length ≤ n) (funds : (xs.map IssueLive.fee).sum ≤ u) :
    (GateOrder.state (ctrl xs out X B a) w n (u,[])).2 = hist xs X B w xs.length := by
  have ok := proceed xs out X B a w [] xs n u rfl
  exact ok.2 (ok.1.mpr ⟨ticks,funds⟩)

theorem good_of_report (q : Ask l labels stage) (c : Line l labels stage)
    (h : reports q (answer X B q (w (addr q))) c) : Good X B c (w (key c)) := by
  cases q with
  | tree => contradiction
  | work d u => subst c; rfl
  | draw d =>
    obtain ⟨v,eq,rfl⟩ := h
    exact eq
  | frame k n size =>
    obtain ⟨f,rfl,ok⟩ := h
    exact ok

theorem good_of_note (c : Line l labels stage) {n : ℕ} (le : n ≤ xs.length)
    (note : noted (ops xs) (hist xs X B w n) c) : Good X B c (w (key c)) := by
  induction n with
  | zero => exact False.elim note
  | succ n ih =>
    have lt : n < xs.length := le
    rw [OnlineReplay.advance xs X B w lt] at note
    rcases note with old | ⟨_,report⟩
    · exact ih lt.le old
    · exact good_of_report X B w (ops xs ⟨n,lt⟩) c report

theorem noted_iff (n u : ℕ) (ticks : xs.length ≤ n) (funds : (xs.map IssueLive.fee).sum ≤ u)
    (fresh : (xs.map key).Nodup) :
    (∀ c ∈ xs, noted (ops xs) (GateOrder.state (ctrl xs out X B a) w n (u,[])).2 c) ↔
      ∀ c ∈ xs, Good X B c (w (key c)) := by
  rw [history xs out X B a w n u ticks funds]
  exact ⟨fun h c hc => good_of_note xs X B w c le_rfl (h c hc),OnlineReplay.all xs X B w fresh⟩

theorem marker (b : ℕ) (fresh : (xs.map key).Nodup) :
    let h := (GateOrder.state (ctrl xs out X B a) w t (t-a-b,[])).2
    (h.length = xs.length ∧ ∀ c ∈ xs, noted (ops xs) h c) ↔
      (IssueCall.source xs).output (GateOrder.state (IssueCursor.ctrl xs X B a) w t
        (start (driver (IssueCall.source xs)) a b)).2 = [()] := by
  rw [IssueLive.iff_success xs X B a b w]
  have enough := (proceed xs out X B a w [] xs t (t-a-b) rfl).1
  constructor
  · rintro ⟨len,notes⟩
    obtain ⟨ticks,funds⟩ := enough.mp len
    exact ⟨ticks,funds,(noted_iff xs out X B a w t _ ticks funds fresh).mp notes⟩
  · rintro ⟨ticks,funds,good⟩
    exact ⟨enough.mpr ⟨ticks,funds⟩,(noted_iff xs out X B a w t _ ticks funds fresh).mpr good⟩

end CST2.OnlineEmbed
#print axioms CST2.OnlineEmbed.debit
#print axioms CST2.OnlineEmbed.stopped
#print axioms CST2.OnlineEmbed.finished
#print axioms CST2.OnlineEmbed.fetch
#print axioms CST2.OnlineEmbed.move
#print axioms CST2.OnlineEmbed.proceed
#print axioms CST2.OnlineEmbed.history
#print axioms CST2.OnlineEmbed.good_of_report
#print axioms CST2.OnlineEmbed.good_of_note
#print axioms CST2.OnlineEmbed.noted_iff
#print axioms CST2.OnlineEmbed.marker
