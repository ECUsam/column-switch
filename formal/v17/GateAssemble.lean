import GateRecall
import GateLocal

/-! Build the stream log from the original machine and single-key
certificates. Only its conditioning relation uses the analysis record. -/
open scoped Classical
noncomputable section
namespace CST2.GateAssemble
open GatePath FreshOrder GateTiming WorkNumbers GateLocal GateRecall
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
variable {J P S : Type} [DecidableEq J] {Y : J → Type}
    (M : Machine Y S) (s : S) (D : Codec P Y)

theorem same_book (x : ∀ j, Y j) (t : ℕ) :
    book (record M) (start s) x D t = book M s x D t := by
  unfold book
  congr 1
  exact funext fun i => same_slot M s D x i.val

theorem same_path (t : ℕ) :
    run (record M) (start s) D t = run M s D t := by
  funext x
  unfold run
  rw [same_book]

variable [∀ i, Fintype (Y i)] {t : ℕ} {r : Profile}
    (fail : Fin t → (∀ j, Y j) → Prop)

theorem transfer (h : Cover M s D fail r) :
    Cover (record M) (start s) D fail r where
  rate := h.rate
  active i w hf := by
    rw [same_slot]
    exact h.active i w hf
  valid_post i w a e he hf := by
    rw [same_slot] at he
    rw [same_book]
    exact h.valid_post i w a e he hf
  ordinary i w k hf hs hn := by
    unfold fresh at hf
    rw [same_pick,show keys (record M) w i.val (start s) = keys M w i.val s from
      keys_eq M s w i.val _] at hf
    exact h.ordinary i w k hf hs hn
  post i w a e he := by
    rw [same_slot] at he
    exact h.post i w a e he

theorem assembled (hr : r ∈ profiles) (h : Cover M s D fail r) :
    AdaptiveExtraction.Local (record M) (start s) (run M s D t) fail r := by
  rw [← same_path]
  exact assemble (record M) (start s) D fail hr (recalls M s D) (transfer M s D fail h)

variable [Fintype J] [∀ j, Nonempty (Y j)] (hr : r ∈ profiles) (h : Cover M s D fail r)

def ledger : StreamUnion.Log (∀ j, Y j) t r :=
  AdaptiveExtraction.ledger (record M) (start s) (run M s D t) fail hr
    (assembled M s D fail hr h)

theorem ledger_path : (ledger M s D fail hr h).path = run M s D t := rfl

theorem ledger_fail : (ledger M s D fail hr h).fail = fail := rfl

end CST2.GateAssemble
#print axioms CST2.GateAssemble.same_book
#print axioms CST2.GateAssemble.same_path
#print axioms CST2.GateAssemble.transfer
#print axioms CST2.GateAssemble.assembled
#print axioms CST2.GateAssemble.ledger_path
#print axioms CST2.GateAssemble.ledger_fail
