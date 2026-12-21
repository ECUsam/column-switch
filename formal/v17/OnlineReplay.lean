import OnlineAsk
import IssueBear
import IssueLive

/-! Embed the fixed schedule as questions indexed by actual positions.
The log contains replies from the tape, including exhausted draws.
Expected values are only used to prove the comparison property. -/
open scoped Classical
noncomputable section
namespace CST2.OnlineReplay
open OnlineAsk IssueCall
open FramedKey JointCodec FlowOwner FlowCore FlowDraw PhaseKeys GateReceipt WorkNumbers
set_option maxHeartbeats 4700000
set_option maxRecDepth 20000

variable {P R : Type} {l : Label} {t : ℕ} {r : Profile}
    {labels : GateTape.Labels P (Ordinary R t)} {stage : P → StageId r}

def strip : Line l labels stage → Ask l labels stage
  | .frame k n h _ => .frame k n h
  | .work d u _ => .work d u
  | .draw p => .draw p.d

theorem strip_key (c : Line l labels stage) : addr (strip c) = key c := by
  cases c <;> rfl

theorem fee {V : Type} (c : Line l labels stage) (f : Reply (strip c) → V) :
    price (erase (send (strip c) f)) = IssueLive.fee c := by
  cases c <;> rfl

theorem permit {V : Type} (c : Line l labels stage) (f : Reply (strip c) → V) (a u : ℕ) :
    allowed a u (erase (send (strip c) f)) ↔ IssueLive.fee c ≤ u := by
  cases c <;> exact and_iff_left trivial

variable (xs : List (Line l labels stage))

def ops (i : Fin xs.length) := strip (xs.get i)

def choose (h : Log (ops xs)) : Option (Fin xs.length) :=
  if g : h.length < xs.length then some ⟨h.length,g⟩ else none

variable [Nonempty (K P R)] (X B : Type) (w : ∀ j, Cell l labels X B j)

def event (i : Fin xs.length) : Event (ops xs) :=
  ⟨i,answer X B (ops xs i) (w (addr (ops xs i)))⟩

def hist : ℕ → Log (ops xs)
  | 0 => []
  | n+1 => if g : n < xs.length then event xs X B w ⟨n,g⟩ :: hist n else hist n

theorem advance {n : ℕ} (lt : n < xs.length) :
    hist xs X B w (n+1) = event xs X B w ⟨n,lt⟩ :: hist xs X B w n := by
  rw [hist,dite_eq_left lt]

theorem length {n : ℕ} (le : n ≤ xs.length) :
    (hist xs X B w n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have lt : n < xs.length := le
    rw [advance xs X B w lt,List.length_cons,ih lt.le]

theorem pick {n : ℕ} (lt : n < xs.length) :
    choose xs (hist xs X B w n) = some ⟨n,lt⟩ := by
  rw [choose,length xs X B w lt.le,dite_eq_left lt]

theorem halt : choose xs (hist xs X B w xs.length) = none := by
  rw [choose,length xs X B w le_rfl,dite_eq_right (lt_irrefl _)]

theorem realized (c : Line l labels stage) (good : Good X B c (w (key c))) :
    reports (strip c) (answer X B (strip c) (w (addr (strip c)))) c := by
  cases c with
  | frame k n h f => exact ⟨f,rfl,good⟩
  | work d u z => exact congrArg (Line.work d u) (Eq.symm good)
  | draw p => exact ⟨p.expected,good,rfl⟩

theorem exact_keys {n : ℕ} (le : n ≤ xs.length) :
    keys (ops xs) (hist xs X B w n) = ((xs.take n).map key).reverse := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have lt : n < xs.length := le
    rw [advance xs X B w lt,List.take_succ_eq_append_getElem lt]
    change addr (strip xs[n]) :: keys (ops xs) (hist xs X B w n) = _
    rw [strip_key,ih lt.le,List.map_append,List.map_singleton,List.reverse_append]
    rfl

theorem prefix_noted (fresh : (xs.map key).Nodup)
    (good : ∀ c ∈ xs, Good X B c (w (key c))) {n : ℕ} (le : n ≤ xs.length) :
    ∀ c ∈ xs.take n, noted (ops xs) (hist xs X B w n) c := by
  induction n with
  | zero => simp
  | succ n ih =>
    have lt : n < xs.length := le
    rw [advance xs X B w lt,List.take_succ_eq_append_getElem lt]
    intro c hc
    rcases List.mem_append.mp hc with old|last
    · exact Or.inl (ih lt.le c old)
    · obtain rfl := List.mem_singleton.mp last
      refine Or.inr ⟨?_,realized X B w _ (good _ (List.getElem_mem lt))⟩
      change addr (strip xs[n]) ∉ keys (ops xs) (hist xs X B w n)
      rw [strip_key,exact_keys xs X B w lt.le,List.mem_reverse]
      exact IssueCursor.new_key xs fresh (List.getElem?_eq_getElem lt)

theorem all (fresh : (xs.map key).Nodup)
    (good : ∀ c ∈ xs, Good X B c (w (key c))) :
    ∀ c ∈ xs, noted (ops xs) (hist xs X B w xs.length) c := by
  simpa only [List.take_length] using prefix_noted xs X B w fresh good le_rfl

open TensorProfile GeneratedSetup IssueRoute
variable {S B Z F L C : Type} {n p : ℕ} {u : Family}
    [Field F] [Fintype F] [Field L] [Algebra F L] [Fintype L] [Fintype C]
    {names : Names t} {q : Routes} {x : World F u}
    (fit : ∀ j, (PadKey.padded l (names.gate j)).length ≤ t)
    (hp : GeneratedSetup.Prime p) (code : BearRun.Numbering F p u)
    (size : n+1 ≤ KeyWords.size l t (wire names IssueRoute.setup))
    (pkt : OpeningFile.Packet S B Z F L C 5 14 p u x)
    (layout : IssueTurnList.Layout pkt.input.tail)
    (tab : IssueBank.Table l names u p q (IssueRaw.tests pkt layout))
    (sep : Function.Injective (taskOf q))
    (pass : ∀ j, (low (q j).digest).val < (IssueProtocol.rate u p j).2)

include sep pass in
theorem bear (A : Type) (v : ∀ j, Cell l names (World F u) A j)
    (good : ∀ c ∈ IssueBear.script fit hp code size pkt layout tab,
      Good (World F u) A c (v (key c))) :
    let ys := IssueBear.script fit hp code size pkt layout tab
    ∀ c ∈ (IssueBank.list tab).flatMap (IssueGate.expand fit),
      noted (ops ys) (hist ys (World F u) A v 29) c := by
  have sc := IssueBear.schedule fit hp code size pkt layout tab sep pass
  intro ys c hc
  rw [← IssueBear.length fit hp code size pkt layout tab sep]
  exact all ys (World F u) A v sc.fresh good c (sc.calls hc)

end CST2.OnlineReplay
#print axioms CST2.OnlineReplay.strip_key
#print axioms CST2.OnlineReplay.fee
#print axioms CST2.OnlineReplay.permit
#print axioms CST2.OnlineReplay.advance
#print axioms CST2.OnlineReplay.length
#print axioms CST2.OnlineReplay.pick
#print axioms CST2.OnlineReplay.halt
#print axioms CST2.OnlineReplay.realized
#print axioms CST2.OnlineReplay.exact_keys
#print axioms CST2.OnlineReplay.prefix_noted
#print axioms CST2.OnlineReplay.all
#print axioms CST2.OnlineReplay.bear
