import IssueProof

/-! The question is fixed before its reply. A policy sees the exact
answer of each earlier question, including parse exhaustion. The small
index D names questions, not their answers. -/
open scoped Classical
noncomputable section
namespace CST2.OnlineAsk
open FramedKey JointCodec FlowOwner FlowCore FlowDraw PhaseKeys GateReceipt
open IssueCall FlowSupplyLog WorkNumbers IssueClaim ConcreteTrace
set_option maxHeartbeats 4900000
set_option maxRecDepth 20000

variable {P R D I : Type} {l : Label} {t : ℕ} {r : Profile}
    {labels : GateTape.Labels P (Ordinary R t)} {stage : P → StageId r}

inductive Ask (l : Label) (labels : GateTape.Labels P (Ordinary R t))
    (stage : P → StageId r) : Type 1
  | frame (k : K P R) (n : ℕ) (h : n+1 ≤ KeyWords.size l t (wire labels k))
  | work (c : Digest) (u : Nonce)
  | draw (d : Draw l labels stage Unit)
  | tree (i : Fin t)

def Reply : Ask l labels stage → Type
  | .frame _ n _ => Fin (n+1) → PadKey.Block
  | .work _ _ => Digest
  | .draw d => Option d.T
  | .tree _ => digest

def addr : Ask l labels stage → J P R t
  | .frame k _ _ => idx k
  | .work c u => task c u
  | .draw d => idx d.k
  | .tree i => .inl (some i)

def resume {V : Type} (d : Draw l labels stage Unit) (f : Option d.T → V) :
    Draw l labels stage V := { d with next := f }

def send {V : Type} : (q : Ask l labels stage) → (Reply q → V) → Action l labels stage V
  | .frame k n h, f => .other (.frame k n h f)
  | .work c u, f => .other (.work c u f)
  | .draw d, f => .draw (resume d f)
  | .tree i, f => .other (.tree i f)

theorem address {V : Type} (q : Ask l labels stage) (f : Reply q → V) :
    FlowCore.position (erase (send q f)) = some (addr q) := by cases q <;> rfl

def reports : (q : Ask l labels stage) → Reply q → Line l labels stage → Prop
  | .frame k n h, x, c => ∃ f, c = .frame k n h f ∧ f x
  | .work d u, z, c => c = .work d u z
  | .draw d, x, c => ∃ v : d.T, x = some v ∧ c = .draw ⟨d,v⟩
  | .tree _, _, _ => False

theorem reported {q : Ask l labels stage} {x : Reply q} {c : Line l labels stage}
    (h : reports q x c) : IssueCall.key c = addr q := by
  cases q with
  | tree => contradiction
  | work => subst c; rfl
  | draw d => obtain ⟨v,_,rfl⟩ := h; rfl
  | frame => obtain ⟨f,rfl,_⟩ := h; rfl

variable (ops : D → Ask l labels stage)

abbrev Event := (i : D) × Reply (ops i)
abbrev Log := List (Event ops)
abbrev Choose := Log ops → Option D

def next (choose : Choose ops) (h : Log ops) : Action l labels stage (Log ops) :=
  match choose h with
  | none => .other .halt
  | some i => send (ops i) (fun x => ⟨i,x⟩ :: h)

def source (choose : Choose ops) (out : Log ops → List I) :
    Source l labels stage (Log ops) (List I) := ⟨[],next ops choose,out⟩

theorem issue {choose : Choose ops} (out : Log ops → List I)
    {h : Log ops} {i : D} (hchoose : choose h = some i) :
    (source ops choose out).step h = send (ops i) (fun x => ⟨i,x⟩ :: h) := by
  simp only [source,next,hchoose]

def keys (h : Log ops) := h.map fun e => addr (ops e.1)

def noted : Log ops → Line l labels stage → Prop
  | [], _ => False
  | e :: h, c => noted h c ∨ (addr (ops e.1) ∉ keys ops h ∧ reports (ops e.1) e.2 c)

theorem hit (e : Event ops) (h : Log ops) (old : addr (ops e.1) ∈ keys ops h)
    (c : Line l labels stage) : noted ops (e::h) c ↔ noted ops h c := by simp [noted,old]

theorem prior (e : Event ops) {h : Log ops} {c : Line l labels stage} (a : noted ops h c) :
    noted ops (e::h) c := Or.inl a

variable [Nonempty (K P R)] (X B : Type)

def answer : (q : Ask l labels stage) → Cell l labels X B (addr q) → Reply q
  | .frame k _ h, y => FlowOwner.read l labels k h y
  | .work _ _, y => y.2
  | .draw d, y => FlowUse.value X B d y
  | .tree _, y => y.2

theorem frame_result {V : Type} (k : K P R) (n : ℕ)
    (h : n+1 ≤ KeyWords.size l t (wire labels k)) (f : (Fin (n+1) → PadKey.Block) → V)
    (s : State V) (y : Cell l labels X B (idx k)) :
    (FlowCore.update X B s (idx k) y (.frame k n h f)).2 =
      f (FlowOwner.read l labels k h y) := by rw [FlowCore.update,dite_eq_left rfl]

theorem work_result {V : Type} (c : Digest) (u : Nonce) (f : Digest → V)
    (s : State V) (y : Cell l labels X B (task c u)) :
    (FlowCore.update X B s (task c u) y (.work c u f)).2 = f y.2 := by
  rw [FlowCore.update,dite_eq_left rfl]

theorem tree_result {V : Type} (i : Fin t) (f : digest → V)
    (s : State V) (y : Cell l labels X B (.inl (some i))) :
    (FlowCore.update X B s (.inl (some i)) y (.tree i f)).2 = f y.2 := by
  rw [FlowCore.update,dite_eq_left rfl]

theorem respond {V : Type} (q : Ask l labels stage) (f : Reply q → V)
    (s : State V) (y : Cell l labels X B (addr q)) :
    (FlowCore.update X B s (addr q) y (erase (send q f))).2 = f (answer X B q y) := by
  cases q with
  | frame k n h => exact frame_result X B k n h f s y
  | work c u => exact work_result X B c u f s y
  | tree i => exact tree_result X B i f s y
  | draw d => exact frame_result X B d.k d.n d.size (fun v => f (FlowLanesMachine.parse d.e d.law d.cap v)) s y

end CST2.OnlineAsk
#print axioms CST2.OnlineAsk.address
#print axioms CST2.OnlineAsk.reported
#print axioms CST2.OnlineAsk.issue
#print axioms CST2.OnlineAsk.hit
#print axioms CST2.OnlineAsk.prior
#print axioms CST2.OnlineAsk.frame_result
#print axioms CST2.OnlineAsk.work_result
#print axioms CST2.OnlineAsk.tree_result
#print axioms CST2.OnlineAsk.respond
