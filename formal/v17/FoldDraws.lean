import DrawLaw

/-! Each fold chooses its rule before drawing its fresh challenge.
Earlier endpoints suppress both the seed event and the fresh test. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.FoldDraws
open Filtration DrawLaw ProductAverage

structure Rule (Z E : Type) [Fintype E] (q : ℚ) where
  bad : Finset Z
  test : Z → E → Prop
  limit : ∀ z, z ∉ bad → ProductAverage.prob (test z) ≤ q
  nonneg : 0 ≤ q

variable {Z B E : Type} [Fintype E]

theorem masked {q : ℚ} (s : Rule Z E q) (active : Prop) (z : Z)
    (h : ¬ (active ∧ z ∈ s.bad)) :
    prob (fun t => active ∧ s.test z t) ≤ q := by
  by_cases ha : active
  · simpa only [ha, true_and] using s.limit z (fun hz => h ⟨ha,hz⟩)
  · simpa [ha,prob] using s.nonneg

variable [Field E] (b : ℕ → ℚ)
  (s₁ : B → Rule Z E (b 1)) (s₂ : B × E → Rule Z E (b 2))
  (s₃ : B × E × E → Rule Z E (b 3))

def events (i : ℕ) (x : Tape Z B E) : Prop :=
  Canonical.events (fun t => (s₁ t).bad) (fun t => (s₂ t).bad)
    (fun t => (s₃ t).bad) i (DrawLaw.drop x)

def fold : ℕ → Tape Z B E → Prop
  | 1, w => (s₁ w.2.1).test w.1 w.2.2.1
  | 2, w => (w.2.2.1 ≠ 0 ∧ w.2.2.1 ≠ 1) ∧
      (s₂ (w.2.1,w.2.2.1)).test w.1 w.2.2.2.1
  | 3, w => ((w.2.2.1 ≠ 0 ∧ w.2.2.1 ≠ 1) ∧
      (w.2.2.2.1 ≠ 0 ∧ w.2.2.2.1 ≠ 1)) ∧
      (s₃ (w.2.1,w.2.2.1,w.2.2.2.1)).test w.1 w.2.2.2.2
  | _, _ => False

theorem measurable :
    ∀ i ∈ ({1,2,3} : Finset ℕ), ∀ x y, (hist Z B E (i+1)).r x y →
      (events b s₁ s₂ s₃ i x ↔ events b s₁ s₂ s₃ i y) := by
  intro i hi x y he
  unfold events
  refine Canonical.measurable _ _ _ i hi (DrawLaw.drop x) (DrawLaw.drop y) ?_
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl <;> exact he

theorem limit [Fintype Z] [Fintype B] :
    ∀ i ∈ ({1,2,3} : Finset ℕ), ∀ x, ¬ events b s₁ s₂ s₃ i x →
      avg (hist Z B E (i+1)) (ind (fold b s₁ s₂ s₃ i)) x ≤ b i := by
  intro i hi x hx
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl
  · exact (avg2 (fun z u => (s₁ u).test z) x).le.trans ((s₁ x.2.1).limit x.1 hx)
  · refine (avg3 (fun z u r t => (r ≠ 0 ∧ r ≠ 1) ∧ (s₂ (u,r)).test z t) x).le.trans ?_
    exact masked _ _ _ hx
  · refine (avg4 (fun z u r s t => ((r ≠ 0 ∧ r ≠ 1) ∧ (s ≠ 0 ∧ s ≠ 1)) ∧
      (s₃ (u,r,s)).test z t) x).le.trans ?_
    exact masked _ _ _ hx

end CST2.FoldDraws
#print axioms CST2.FoldDraws.masked
#print axioms CST2.FoldDraws.measurable
#print axioms CST2.FoldDraws.limit
