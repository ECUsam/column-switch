import DualRecover
import DualCharges
import DualReady

/-! Discharge the extraction implication for the two-anchor protocol.
The ordered event is covered by the original SoundOff interface. For
ordinary verification the work order follows from the already charged
parser stop. There is no work-order test in Result.bad. -/
open scoped Classical
noncomputable section
namespace CST2.DualSound
open HybridExperiment DualRegister DualJournal DualPacket DualDocket DualCharges
set_option maxRecDepth 25000
set_option maxHeartbeats 6500000

variable {Spec F K Ω X : Type} [Field F] [Field K] [Fintype F] [Fintype K]
  [Algebra F K] {p t : ℕ} [CharP F p] [Fintype Ω]
  {c : Config Spec F K p}

section Pointwise

variable {g : Gates Ω p t .hybrid} (v : View Spec X g) (w : Ω)
    (d : Result c t)

/-- Each failure test is charged even if the same execution has many
openings, repeated queries, or more than one item in a slot. -/
theorem ordered (log : d.journal = capture v w) (parse : d.parsed)
    (setup : ¬ d.code) (hs : Snapshot v w) (hr : Receipts v w)
    (clear : ∀ i, ¬d.localFail i) : ¬ d.orderedBad := by
  rcases d with ⟨j,b⟩
  change j = capture v w at log
  subst j
  rintro ⟨e,he,check,order,bad⟩
  exact bad (DualRecover.recover v w e.item hs hr (parse e he) check order
    (code_clear b setup e he) (all_clear b clear e he))

theorem before_stop (log : d.journal = capture v w)
    (hr : HybridTargetsFrame.Ready v.iv (v.logs w)) : d.bad ↔ d.orderedBad := by
  rcases d with ⟨j,b⟩
  change j = capture v w at log
  subst j
  constructor
  · rintro ⟨e,he,check,bad⟩
    exact ⟨e,he,check,work_ordered v w hr e.item.work check.work,bad⟩
  · rintro ⟨e,he,check,_,bad⟩
    exact ⟨e,he,check,bad⟩

theorem every (log : d.journal = capture v w) (parse : d.parsed)
    (setup : ¬ d.code) (hr : HybridTargetsFrame.Ready v.iv (v.logs w))
    (clear : ∀ i, ¬d.localFail i) :
    ∀ e ∈ d.batch.entries, Checks e.item → e.item.success := by
  obtain ⟨snap,receipts⟩ := replay v w hr
  have ok := ordered v w d log parse setup snap receipts clear
  exact fun e he ha => of_not_not fun bad =>
    ok ((before_stop v w d log hr).mp ⟨e,he,ha,bad⟩)

end Pointwise

variable {z : Ω → Result c t} {a : Audit z} (v : View Spec X a.gates)

/-- Structural consistency only. The decoder uses the actual journal
and the two tail masks and column arrays are its frozen lookups. -/
structure Aligned : Prop where
  journal : ∀ w, (z w).journal = capture v w
  parsed : ∀ w, (z w).parsed

theorem soundOff (m : Aligned v) :
    Hybrid.SoundOff v (fun w => (z w).orderedBad) (fun w => (z w).code) := by
  intro w setup snap receipts clear
  exact ordered v w (z w) (m.journal w) (m.parsed w) setup snap receipts clear

theorem ordinary (m : Aligned v) :
    DualReady.Safe v (fun w => (z w).bad) (fun w => (z w).code) := by
  intro w setup stop clear bad
  obtain ⟨snap,receipts⟩ := replay v w stop
  exact soundOff v m w setup snap receipts clear
    ((before_stop v w (z w) (m.journal w) stop).mp bad)

theorem indexed (m : Aligned v) (over : Ω → Prop) :
    DualReady.Safe v (fun w => (z w).bad) (fun w => (z w).code ∨ over w) :=
  fun w no => ordinary v m w (fun h => no (.inl h))

end CST2.DualSound
