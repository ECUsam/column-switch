import FreshLedger
import StreamExtraction

/-! Construct the log, including its failure predicate, from an adaptive
reader and the actual typed opening events. The ledger takes local
certificates on single unread coordinates, not a probability bound on
the global failure event. -/
open scoped Classical
noncomputable section
namespace CST2.AdaptiveExtraction
open GateOrder FreshOrder FreshLedger GateMatch WorkNumbers StreamExtraction
open PathOpening ProductAverage
set_option maxHeartbeats 2500000
set_option maxRecDepth 6700

variable {J H : Type} [DecidableEq J] {Y : J → Type} [∀ i, Fintype (Y i)]
  {t : ℕ} {r : Profile}
  (M : Machine Y H) (s : H) (path : (∀ j, Y j) → GateMatch.Path t (2^64) (2^256))
  (fail : Fin t → (∀ j, Y j) → Prop)

structure Local (r : Profile) : Prop where
  fees : ∀ x i, i ∈ (path x).gates →
    (0 ≤ (path x).η i ∧ (path x).η i ≤ xi r) ∧
    (path x).η i * ((path x).g i : ℚ) / (2^64:ℕ) ≤ alpha r
  gates : ∀ i : Fin t, ∀ x y, (history M i.val s).r x y →
    (i ∈ (path x).gates ↔ i ∈ (path y).gates) ∧
    targets (path x) i = targets (path y) i
  work : ∀ i : Fin t, ∀ x y, (history M i.val s).r x y →
    (i ∈ (path x).work ↔ i ∈ (path y).work) ∧
    (i ∈ (path x).work → eligible (path x) i = eligible (path y) i ∧
      ∀ j ∈ eligible (path x) i, (path x).η j = (path y).η j ∧ (path x).g j = (path y).g j)
  labels : ∀ i x, i ∈ (path x).gates → exposed M s i.val x (fun w => (path w).label i)
  lows : ∀ i x, i ∈ (path x).work → exposed M s i.val x (fun w => (path w).low i)
  inactive : ∀ i x, i ∉ (path x).keys → ∀ y, (history M i.val s).r x y → ¬ fail i y
  known : ∀ i x, i ∈ (path x).known →
    direct M s i.val x (fail i) ((path x).η ((path x).owner i))
  other : ∀ i x, i ∈ (path x).keys → i ∉ (path x).known →
    direct M s i.val x (fail i) (beta r) ∨ pending M s i.val x (fail i) (2^256) (xi r)

variable [Fintype J] [∀ i, Nonempty (Y i)]

def ledger (hr : r ∈ profiles) (h : Local M s path fail r) :
    StreamUnion.Log (∀ j, Y j) t r where
  path := path
  hist i := history M i.val s
  fail := fail
  hα := (WorkNumbers.certificate hr).2.2.1
  hβ := (WorkNumbers.certificate hr).2.2.2.1
  hξ := (WorkNumbers.certificate hr).2.1
  fees := h.fees
  beforeGate := h.gates
  beforeWork := h.work
  uniformLabel i x hg := FreshLedger.label M s i.val x (h.labels i x hg)
  uniformLow i x hw := FreshLedger.low M s i.val x (h.lows i x hw)
  inactive := h.inactive
  postKey i x hk := FreshLedger.known M s i.val x (h.known i x hk)
  otherKey i x hk hn := (h.other i x hk hn).imp
    (FreshLedger.known M s i.val x) (FreshLedger.unknown_key M s i.val x)

variable {I S B D X V F K C : Type} [DecidableEq S] [DecidableEq D]
  [Fintype D] [Nonempty D] [Fintype X] [Field F] [Field K] [Algebra F K]
  [Fintype F] [Fintype K] [Fintype C] {a b : ℕ}
  (tr : (∀ j, Y j) → I → Transcript F K C a b)
  (occurs : (∀ j, Y j) → I → Prop)
  (slot : ∀ w i, Fin (entries (tr w i)).length → Fin t)
  (hr : r ∈ profiles) (h : Local M s path (assigned tr occurs slot) r)
  (A : StreamCausal.Data S B D X (ledger M s path (assigned tr occurs slot) hr h))
  (decode : S → List Bool → B → Option V)
  (asks : (∀ j, Y j) → I → S → D → List Bool → B → V → Prop)

/-- All candidate openings share one finite machine, work path and
ordered tree log. Each failure is the actual disjunction at its slot. -/
theorem extract (setup : (∀ j, Y j) → Prop) (ht : 1 ≤ t) (htK : t ≤ 2^128)
    (hs : prob setup ≤ r.setup)
    (hl : ∀ w i, ¬ setup w → occurs w i → agree _ A decode asks w i → setupOK (tr w i)) :
    prob (failure _ A decode asks tr occurs) <
      (875000001/1000000000)*t/WorkBudget.K :=
  independent (ledger M s path (assigned tr occurs slot) hr h) A decode asks tr occurs
    slot setup hr ht htK hs hl (fun _ _ hh => hh)

end CST2.AdaptiveExtraction
#print axioms CST2.AdaptiveExtraction.extract
