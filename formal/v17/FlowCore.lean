import FlowOwner
import ReadGraphFrames
import AuditProgram

/-! A bounded controller and its oracle interpretation. A step is a
whole framed read, a work lookup, observation of a reserved tree coin,
or a stop. The two interpreters use the same front end and cost test. -/
open scoped Classical
noncomputable section
namespace CST2.FlowCore
open GateReceipt JointCodec FramedKey FlowOwner PermPath ConcreteTrace
open JointSpace TreeMachine JointProgram
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

variable {P R V U : Type} {l : Label} {t : ℕ}
    {labels : GateTape.Labels P (Ordinary R t)}

inductive Op (l : Label) (labels : GateTape.Labels P (Ordinary R t)) (V : Type) where
  | halt
  | tree (i : Fin t) (next : digest → V)
  | work (d : Digest) (u : Nonce) (next : Digest → V)
  | frame (k : K P R) (n : ℕ) (fit : n+1 ≤ KeyWords.size l t (wire labels k))
      (next : (Fin (n+1) → PadKey.Block) → V)

abbrev State (V : Type) := ℕ × V

def price : Op l labels V → ℕ
  | .halt | .tree _ _ => 0
  | .work _ _ _ => 1
  | .frame k n _ _ => (PadKey.padded l (wire labels k)).length + n

def position : Op l labels V → Option (J P R t)
  | .halt => none
  | .tree i _ => some (.inl (some i))
  | .work d u _ => some (task d u)
  | .frame k _ _ _ => some (idx k)

structure Driver (l : Label) (labels : GateTape.Labels P (Ordinary R t)) (V U : Type) where
  step : V → Op l labels V
  output : V → U
  start : V

variable (g : Driver l labels V U) (a : ℕ)

def allowed (a budget : ℕ) (op : Op l labels V) : Prop :=
  price op ≤ budget ∧ match op with | .tree i _ => i.val < a | _ => True

def instruction (s : State V) : Op l labels V :=
  if allowed a s.1 (g.step s.2) then g.step s.2 else .halt

theorem cost (s : State V) : price (instruction g a s) ≤ s.1 := by
  unfold instruction
  split
  · next h => exact h.1
  · exact Nat.zero_le _

theorem reserved (s : State V) {i : Fin t} {f : digest → V}
    (h : instruction g a s = .tree i f) : i.val < a := by
  unfold instruction at h
  split at h
  · next h' => rw [h] at h'; exact h'.2
  · contradiction

def run {X : Type} (z : Other (Private X) digest t) : ℕ → State V → Query U
  | 0, s => .done (g.output s.2)
  | m+1, s =>
    match instruction g a s with
    | .halt => .done (g.output s.2)
    | .tree i f => run z m (s.1, f (z.2 i))
    | .work d u f => run z m (s.1-1, f (z.1.2 (d,u)))
    | .frame k n _ f =>
      ReadGraphFrames.request l (wire labels k) n (g.output s.2)
        (fun v => run z m (s.1-((PadKey.padded l (wire labels k)).length+n), f v))

def start (b : ℕ) : State V := (t-a-b,g.start)

def code {X : Type} (b : ℕ) (z : Other (Private X) digest t) := run g a z t (start g a b)

variable (X B : Type)

abbrev Cell (l : Label) (labels : GateTape.Labels P (Ordinary R t))
    [Nonempty (K P R)] (X B : Type) := JointSpace.Y (owner l labels) X B

variable [Nonempty (K P R)]

def update (s : State V) (j : J P R t) (y : Cell l labels X B j) :
    Op l labels V → State V
  | .halt => s
  | .tree i f =>
    if h : j = .inl (some i) then (s.1,f ((h ▸ y : Cell l labels X B (.inl (some i))).2)) else s
  | .work d u f =>
    if h : j = task d u then (s.1-1,f ((h ▸ y : Cell l labels X B (task d u)).2)) else s
  | .frame k n fit f =>
    if h : j = idx k then
      (s.1-((PadKey.padded l (wire labels k)).length+n),
       f (FlowOwner.read l labels k fit (h ▸ y : Cell l labels X B (idx k)))) else s

def machine : FreshOrder.Machine (Cell l labels X B) (State V) where
  pick s := position (instruction g a s)
  step s j y := update X B s j y (instruction g a s)

theorem stops (s : State V) (h : instruction g a s = .halt) :
    (machine g a X B).pick s = none := by
  simp only [machine,h,position]

end CST2.FlowCore
#print axioms CST2.FlowCore.cost
#print axioms CST2.FlowCore.reserved
#print axioms CST2.FlowCore.stops
