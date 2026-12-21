import DualPacket

/-! A finite output can contain any number of openings. The journal,
sampling functions and table formats are shared across this output.
Slots are assigned before filtering by acceptance. Extra postings can
account for keys that have no verified opening. -/
open scoped Classical
noncomputable section
namespace CST2.DualDocket
open DualRegister DualPacket DualJournal
set_option maxRecDepth 22000
set_option maxHeartbeats 5200000
set_option genSizeOf false
set_option genInjectivity false

variable {Spec F K : Type} [Field F] [Field K] [Fintype F] [Fintype K]
  [Algebra F K] {p t : ℕ} [CharP F p]

def posted (owner : ℕ → Fin t) (xs : List Prop) (i : Fin t) : Prop :=
  ∃ k : Fin xs.length, owner k.val = i ∧ xs.get k

theorem unpost (owner : ℕ → Fin t) (xs : List Prop) :
    (∃ i, posted owner xs i) ↔ PathEvents.hit xs := by
  constructor
  · rintro ⟨_,k,_,h⟩
    exact ⟨xs.get k, List.get_mem xs k,h⟩
  · rintro ⟨a,ha,pa⟩
    obtain ⟨k,he⟩ := List.mem_iff_get.mp ha
    exact ⟨owner k.val,k,rfl,he.symm ▸ pa⟩

structure Entry (c : Config Spec F K p) (j : Journal Spec) (h : Streams K) (t : ℕ) where
  ref : Commit K
  item : Item c j h ref
  slot : ℕ → Fin t

structure Batch (c : Config Spec F K p) (j : Journal Spec) (t : ℕ) where
  draws : Streams K
  entries : List (Entry c j draws t)
  extras : Fin t → List Prop

variable {c : Config Spec F K p} {j : Journal Spec} (b : Batch c j t)

def Batch.parsed := ∀ e ∈ b.entries, Loaded e.item

def Batch.code := ∃ e ∈ b.entries, ¬e.item.turns.setup

def Batch.localFail (i : Fin t) := PathEvents.hit (b.extras i) ∨
  ∃ e ∈ b.entries, posted e.slot e.item.fees i

def Batch.bad := ∃ e ∈ b.entries, Checks e.item ∧ ¬ e.item.success

def Batch.orderedBad := ∃ e ∈ b.entries,
  Checks e.item ∧ j.order e.item.work ∧ ¬ e.item.success

theorem all_clear (no : ∀ i, ¬ b.localFail i) :
    ∀ e ∈ b.entries, ¬ PathEvents.hit e.item.fees := by
  intro e he bad
  obtain ⟨i,hi⟩ := (unpost e.slot e.item.fees).mpr bad
  exact no i (.inr ⟨e,he,hi⟩)

theorem code_clear (no : ¬b.code) : ∀ e ∈ b.entries, e.item.turns.setup :=
  fun e he => of_not_not fun ne => no ⟨e,he,ne⟩

/-- Output type used independently of the underlying finite simulator.
Only the corresponding raw journal is required to match the execution. -/
structure Result (c : Config Spec F K p) (t : ℕ) where
  journal : Journal Spec
  batch : Batch c journal t

def Result.bad (z : Result c t) := z.batch.bad
def Result.orderedBad (z : Result c t) := z.batch.orderedBad
def Result.code (z : Result c t) := z.batch.code
def Result.localFail (z : Result c t) := z.batch.localFail
def Result.parsed (z : Result c t) := z.batch.parsed

end CST2.DualDocket
