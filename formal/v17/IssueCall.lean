import IssueClaim

/-! Replay of a claimed opening. A failed comparison, an exhausted
draw and a budget cutoff cannot advance the output cursor. The
transcript's acceptance and extraction predicates are never consulted. -/
open scoped Classical
noncomputable section
namespace CST2.IssueCall
open FramedKey JointCodec FlowOwner FlowCore FlowDraw PhaseKeys GateReceipt
open FlowSupplyLog WorkNumbers IssueClaim
set_option maxHeartbeats 3600000
set_option maxRecDepth 18400

variable {P R : Type} {l : Label} {t : ℕ} {r : Profile}
    {labels : GateTape.Labels P (Ordinary R t)} {stage : P → StageId r}

abbrev PC := Option ℕ
abbrev File := List Unit

structure Probe (l : Label) (labels : GateTape.Labels P (Ordinary R t))
    (stage : P → StageId r) where
  d : Draw l labels stage Unit
  expected : d.T

def Probe.claim (p : Probe l labels stage) : Test := .mk p.d.test p.expected
def Probe.key (p : Probe l labels stage) : J P R t := idx p.d.k

def after (n : ℕ) (check : Prop) : PC := if check then some n else none

def Probe.run (p : Probe l labels stage) (next : ℕ) : Draw l labels stage PC :=
  { p.d with next := fun x => after next (x = some p.expected) }

inductive Line (l : Label) (labels : GateTape.Labels P (Ordinary R t))
    (stage : P → StageId r) : Type 1
  | frame (k : K P R) (n : ℕ) (h : n+1 ≤ KeyWords.size l t (wire labels k))
      (test : (Fin (n+1) → PadKey.Block) → Prop)
  | work (c : Digest) (u : Nonce) (z : Digest)
  | draw (p : Probe l labels stage)

def key : Line l labels stage → J P R t
  | .frame k _ _ _ => idx k
  | .work d u _ => task d u
  | .draw p => p.key

def command (next : ℕ) : Line l labels stage → Action l labels stage PC
  | .frame k n h f => .other (.frame k n h (fun v => after next (f v)))
  | .work d u z => .other (.work d u (fun v => after next (v = z)))
  | .draw p => .draw (p.run next)

variable (xs : List (Line l labels stage))

def source : Source l labels stage PC File where
  start := some 0
  step pc := match pc with
    | none => .other .halt
    | some i => match xs[i]? with
      | none => .other .halt
      | some c => command (i+1) c
  output pc := if pc = some xs.length then [()] else []

theorem advance (i : ℕ) {c : Line l labels stage} (h : xs[i]? = some c) :
    (source xs).step (some i) = command (i+1) c := by simp [source,h]

theorem finished : (source xs).output (some xs.length) = [()] := by simp [source]

theorem silent {pc : PC} (n : pc ≠ some xs.length) : (source xs).output pc = [] := by
  simp [source,n]

theorem position (n : ℕ) (c : Line l labels stage) :
    FlowCore.position (FlowDraw.erase (command n c)) = some (key c) := by cases c <;> rfl

variable [Nonempty (K P R)] (X B : Type)

def Good : (c : Line l labels stage) → Cell l labels X B (key c) → Prop
  | .frame k _ h f, y => f (FlowOwner.read l labels k h y)
  | .work _ _ z, y => y.2 = z
  | .draw p, y => FlowUse.value X B p.d y = some p.expected

theorem frame_pc (k : K P R) (m : ℕ) (h : m+1 ≤ KeyWords.size l t (wire labels k))
    (f : (Fin (m+1) → PadKey.Block) → PC) (s : State PC) (y : Cell l labels X B (idx k)) :
    (FlowCore.update (l:=l) (labels:=labels) X B s (idx k) y (.frame k m h f)).2 =
    f (FlowOwner.read l labels k h y) := by
  rw [FlowCore.update,dite_eq_left rfl]

theorem work_pc (c : Digest) (u : Nonce) (f : Digest → PC) (s : State PC)
    (y : Cell l labels X B (task c u)) :
    (FlowCore.update (l:=l) (labels:=labels) X B s (task c u) y (.work c u f)).2 = f y.2 := by
  rw [FlowCore.update,dite_eq_left rfl]

theorem change_pc (n : ℕ) (c : Line l labels stage) (s : State PC)
    (y : Cell l labels X B (key c)) :
    (FlowCore.update X B s (key c) y (FlowDraw.erase (command n c))).2 = after n (Good X B c y) := by
  cases c with
  | frame k m h f =>
    exact frame_pc X B k m h (fun v => after n (f v)) s y
  | work c u z =>
    exact work_pc X B c u (fun v => after n (v = z)) s y
  | draw p =>
    exact frame_pc X B p.d.k p.d.n p.d.size
      (fun v => after n (FlowLanesMachine.parse p.d.e p.d.law p.d.cap v = some p.expected)) s y

end CST2.IssueCall
#print axioms CST2.IssueCall.advance
#print axioms CST2.IssueCall.finished
#print axioms CST2.IssueCall.silent
#print axioms CST2.IssueCall.position
#print axioms CST2.IssueCall.frame_pc
#print axioms CST2.IssueCall.work_pc
#print axioms CST2.IssueCall.change_pc
