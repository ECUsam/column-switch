import DualDocket

/-! The failures are computed from the filed local tests. A certificate
of fresh coordinates and per-key conditional bounds is still required.
There is no parameter for an opening failure or an extraction guarantee. -/
open scoped Classical
noncomputable section
namespace CST2.DualCharges
open DualRegister DualDocket GateMatch Filtration HybridLocal HybridExperiment
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option genSizeOf false
set_option genInjectivity false

variable {Spec F K Ω : Type} [Field F] [Field K] [Fintype F] [Fintype K]
  [Algebra F K] {p t : ℕ} [CharP F p] [Fintype Ω]
  {c : Config Spec F K p} (z : Ω → Result c t)

def event (i : Fin t) (w : Ω) := (z w).localFail i

abbrev PathAt (t : ℕ) := GateMatch.Path t (2^64) (2^256)

structure Audit where
  path : Ω → PathAt t
  hist : Fin t → Setoid Ω
  tariff : ∀ x i, i ∈ (path x).gates → 0 ≤ (path x).η i ∧
    ((path x).η i, (path x).g i) ∈ etas p .hybrid
  beforeGate : ∀ i x y, (hist i).r x y →
    (i ∈ (path x).gates ↔ i ∈ (path y).gates) ∧
    targets (path x) i = targets (path y) i
  beforeWork : ∀ i x y, (hist i).r x y →
    (i ∈ (path x).work ↔ i ∈ (path y).work) ∧
    (i ∈ (path x).work → eligible (path x) i = eligible (path y) i ∧
      ∀ j ∈ eligible (path x) i, (path x).η j = (path y).η j ∧ (path x).g j = (path y).g j)
  label : ∀ i x, i ∈ (path x).gates → ∀ d,
    avg (hist i) (ind fun y => (path y).label i = d) x ≤ 1 / ((2^256:ℕ):ℚ)
  low : ∀ i x, i ∈ (path x).work → ∀ d : ℕ,
    avg (hist i) (ind fun y => ((path y).low i).val = d) x ≤ 1 / ((2^64:ℕ):ℚ)
  inactive : ∀ i x, i ∉ (path x).keys → ∀ y, (hist i).r x y → ¬ event z i y
  postKey : ∀ i x, i ∈ (path x).known →
    avg (hist i) (ind (event z i)) x ≤ (path x).η ((path x).owner i)
  otherKey : ∀ i x, i ∈ (path x).keys → i ∉ (path x).known →
    (∃ e ∈ nongated p .hybrid, avg (hist i) (ind (event z i)) x ≤ e) ∨
    GateCharge.Guess (hist i) x (event z i) (2^256) (xi p .hybrid)

variable {z}

def Audit.gates (a : Audit z) : Gates Ω p t .hybrid where
  path := a.path
  hist := a.hist
  fail := event z
  hα := (bounds p .hybrid c.prime).1
  hβ := (bounds p .hybrid c.prime).2.1
  hξ := (bounds p .hybrid c.prime).2.2.1
  fees := by
    intro x i hi
    obtain ⟨hp,he⟩ := a.tariff x i hi
    obtain ⟨h₁,h₂⟩ := gated he
    refine ⟨⟨hp,h₂⟩,?_⟩
    rw [show ((2^64:ℕ):ℚ) = WorkBudget.H by decide +kernel]
    exact h₁
  beforeGate := a.beforeGate
  beforeWork := a.beforeWork
  uniformLabel := a.label
  uniformLow := a.low
  inactive := a.inactive
  postKey := a.postKey
  otherKey := by
    intro i x hi hu
    rcases a.otherKey i x hi hu with ⟨_,he,le⟩|guess
    · exact .inl (le.trans (key he))
    · exact .inr guess

theorem exact_failure (a : Audit z) (i : Fin t) (w : Ω) :
    a.gates.fail i w ↔ (z w).batch.localFail i := Iff.rfl

end CST2.DualCharges
