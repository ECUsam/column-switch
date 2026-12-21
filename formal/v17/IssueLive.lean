import IssueCursor

/-! The straight-line replay is live exactly when all three finite
checks pass. Positions need not be distinct keys: each read, including
a repeat, consumes its price and tests the same supplied coordinate. -/
open scoped Classical
noncomputable section
namespace CST2.IssueLive
open IssueCall IssueCursor FramedKey JointCodec FlowOwner FlowCore FlowDraw PhaseKeys
open GateReceipt WorkNumbers
set_option maxHeartbeats 3500000
set_option maxRecDepth 15000

variable {P R : Type} {l : Label} {t : ℕ} {r : Profile}
    {labels : GateTape.Labels P (Ordinary R t)} {stage : P → StageId r}

def fee (c : Line l labels stage) : ℕ := FlowCore.price (FlowDraw.erase (command 0 c))

theorem permit (a u i : ℕ) (c : Line l labels stage) :
    allowed a u (FlowDraw.erase (command i c)) ↔ fee c ≤ u := by
  cases c <;> exact and_iff_left trivial

variable [Nonempty (K P R)] (xs : List (Line l labels stage))
    (X B : Type) (a : ℕ) (w : ∀ j, Cell l labels X B j)

theorem frame_debit (k : K P R) (m : ℕ) (h : m+1 ≤ KeyWords.size l t (wire labels k))
    (f : (Fin (m+1) → PadKey.Block) → PC) (s : State PC) (y : Cell l labels X B (idx k)) :
    (FlowCore.update (l:=l) (labels:=labels) X B s (idx k) y (.frame k m h f)).1 =
    s.1 - ((PadKey.padded l (wire labels k)).length + m) := by
  rw [FlowCore.update,dite_eq_left rfl]

theorem work_debit (c : Digest) (u : Nonce) (f : Digest → PC) (s : State PC)
    (y : Cell l labels X B (task c u)) :
    (FlowCore.update (l:=l) (labels:=labels) X B s (task c u) y (.work c u f)).1 = s.1-1 := by
  rw [FlowCore.update,dite_eq_left rfl]

theorem debit (s : State PC) (i : ℕ) (c : Line l labels stage)
    (y : Cell l labels X B (key c)) :
    (FlowCore.update X B s (key c) y (FlowDraw.erase (command i c))).1 = s.1 - fee c := by
  cases c with
  | frame k m h f =>
    exact frame_debit X B k m h (fun v => after i (f v)) s y
  | work c u z =>
    exact work_debit X B c u (fun v => after i (v = z)) s y
  | draw p =>
    exact frame_debit X B p.d.k p.d.n p.d.size
      (fun v => after i (FlowLanesMachine.parse p.d.e p.d.law p.d.cap v = some p.expected)) s y

theorem stopped (n : ℕ) (s : State PC) (h : instruction (driver (source xs)) a s = .halt) :
    GateOrder.state (ctrl xs X B a) w n s = s := by
  cases n with
  | zero => rfl
  | succ n => rw [GateOrder.state,stops _ _ _ _ _ h]

theorem idle (n u : ℕ) (pc : PC) (h : (source xs).step pc = .other .halt) :
    GateOrder.state (ctrl xs X B a) w n (u,pc) = (u,pc) := by
  apply stopped
  change (if allowed a u (FlowDraw.erase ((source xs).step pc)) then
    FlowDraw.erase ((source xs).step pc) else .halt) = _
  rw [h,FlowDraw.erase,ite_self]

omit [Nonempty (K P R)] in
theorem fetch {i : ℕ} {c : Line l labels stage} (get : xs[i]? = some c) (u : ℕ) :
    instruction (driver (source xs)) a (u,some i) =
    if fee c ≤ u then FlowDraw.erase (command (i+1) c) else .halt := by
  change (if allowed a u (FlowDraw.erase ((source xs).step (some i))) then
    FlowDraw.erase ((source xs).step (some i)) else .halt) = _
  rw [advance xs i get,permit]
  by_cases can : fee c ≤ u
  · simp only [ite_eq_left can]
  · simp only [ite_eq_right can]

theorem move (n u : ℕ) {i : ℕ} {c : Line l labels stage}
    (get : xs[i]? = some c) (can : fee c ≤ u) :
    GateOrder.state (ctrl xs X B a) w (n+1) (u,some i) =
      GateOrder.state (ctrl xs X B a) w n
        (u-fee c,after (i+1) (Good X B c (w (key c)))) := by
  have op := (fetch xs a get u).trans (ite_eq_left can)
  have pick : (ctrl xs X B a).pick (u,some i) = some (key c) := by
    change FlowCore.position (instruction _ _ _) = _
    rw [op,IssueCall.position]
  rw [GateOrder.state,pick]
  apply congrArg (GateOrder.state (ctrl xs X B a) w n)
  change FlowCore.update X B (u,some i) (key c) (w (key c))
    (instruction (driver (source xs)) a _) = _
  rw [op]
  exact Prod.ext (debit _ _ _ _ _ _) (change_pc _ _ _ _ _ _)

theorem proceed (pre rest : List (Line l labels stage)) (n u : ℕ) (join : xs = pre ++ rest) :
    (GateOrder.state (ctrl xs X B a) w n (u,some pre.length)).2 = some xs.length ↔
      rest.length ≤ n ∧ (rest.map fee).sum ≤ u ∧ ∀ c ∈ rest, Good X B c (w (key c)) := by
  induction rest generalizing pre n u with
  | nil =>
    rw [List.append_nil] at join
    subst pre
    rw [idle xs X B a w n u _ (by simp [source])]
    simp
  | cons c cs ih =>
    have get : xs[pre.length]? = some c := by
      rw [join,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
      rfl
    have ne : pre.length ≠ xs.length := by rw [join,List.length_append,List.length_cons]; omega
    cases n with
    | zero => simp [GateOrder.state,ne]
    | succ n =>
      by_cases can : fee c ≤ u
      · rw [move xs X B a w n u get can]
        by_cases good : Good X B c (w (key c))
        · have next := ih (pre ++ [c]) n (u-fee c) (by rw [List.append_assoc]; exact join)
          rw [List.length_append,List.length_singleton] at next
          rw [after,ite_eq_left good,next]
          have pay : (cs.map fee).sum ≤ u-fee c ↔ fee c + (cs.map fee).sum ≤ u := by omega
          simp [pay,good]
        · rw [after,ite_eq_right good,idle xs X B a w n _ none rfl]
          simp [good]
      · have halt := (fetch xs a get u).trans (ite_eq_right can)
        rw [stopped xs X B a w _ _ halt]
        have short : ¬ fee c + (cs.map fee).sum ≤ u := by omega
        simp [ne,short]

theorem iff_success (b : ℕ) (v : ∀ j, Cell l labels X B j) :
    (source xs).output (GateOrder.state (ctrl xs X B a) v t
      (start (driver (source xs)) a b)).2 = [()] ↔
    xs.length ≤ t ∧ (xs.map fee).sum ≤ t-a-b ∧ ∀ c ∈ xs, Good X B c (v (key c)) := by
  rw [← proceed xs X B a v [] xs t (t-a-b) rfl]
  change (if _ then [()] else []) = [()] ↔ _
  split
  · next ok => exact iff_of_true rfl ok
  · next fail => exact iff_of_false (by decide) fail

theorem success (b : ℕ) (v : ∀ j, Cell l labels X B j)
    (len : xs.length ≤ t) (fit : (xs.map fee).sum ≤ t-a-b)
    (good : ∀ c ∈ xs, Good X B c (v (key c))) :
    (source xs).output (GateOrder.state (ctrl xs X B a) v t
      (start (driver (source xs)) a b)).2 = [()] :=
  (iff_success xs X B a b v).mpr ⟨len,fit,good⟩

end CST2.IssueLive
#print axioms CST2.IssueLive.permit
#print axioms CST2.IssueLive.frame_debit
#print axioms CST2.IssueLive.work_debit
#print axioms CST2.IssueLive.debit
#print axioms CST2.IssueLive.stopped
#print axioms CST2.IssueLive.idle
#print axioms CST2.IssueLive.fetch
#print axioms CST2.IssueLive.move
#print axioms CST2.IssueLive.proceed
#print axioms CST2.IssueLive.iff_success
#print axioms CST2.IssueLive.success
