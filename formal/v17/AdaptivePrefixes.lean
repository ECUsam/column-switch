import PrefixBudget

/-! Appendix A.4, in the finite uniform experiment conditional on an
arbitrary frozen entry. All averages are over full completions of a
prefix. A final challenge can remain hidden in Ω after all four reveals. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.Adaptive
open Filtration Potential Prefix Charges PrefixBudget
set_option maxHeartbeats 900000

variable {Ω : Type} [Fintype Ω]

def prob (E : Ω → Prop) : ℚ :=
  ((univ.filter E).card : ℚ) / Fintype.card Ω

theorem avg_prob (E : Ω → Prop) (x : Ω) : avg ⊤ (ind E) x = prob E := by
  rw [avg_univ, prob]
  simp [ind]

theorem adapted (h : ℕ → Setoid Ω) (A : ℕ → Ω → Prop) (u : ℕ) {x y : Ω}
    (hxy : (h u).r x y) : V h A δ u x = V h A δ u y := by
  unfold V term avg
  rw [fiber_eq hxy]

/-- A retained event is charged at or before its decision time, with
every earlier potential strictly below one. -/
theorem first_cross {v : ℕ → ℚ} (h0 : v 0 < 1) {m : ℕ} (h : 1 ≤ v (m+1)) :
    ∃ u ≤ m, (∀ k ≤ u, v k < 1) ∧ 1 ≤ v (u+1) := by
  suffices (∀ n : ℕ, (∀ k ≤ n, v k < 1) ∨
      ∃ u < n, (∀ k ≤ u, v k < 1) ∧ 1 ≤ v (u+1)) by
    rcases this (m+1) with hs | ⟨u,hu,hs,ht⟩
    · exact (h.not_gt (hs _ le_rfl)).elim
    · exact ⟨u,Nat.le_of_lt_succ hu,hs,ht⟩
  intro n
  induction n with
  | zero =>
    left
    intro k hk
    rw [Nat.eq_zero_of_le_zero hk]
    exact h0
  | succ n ih =>
    rcases ih with hs | ⟨u,hu,hs,ht⟩
    · by_cases hn : v (n+1) < 1
      · left
        intro k hk
        rcases eq_or_lt_of_le hk with rfl|hkn
        · exact hn
        · exact hs _ (Nat.le_of_lt_succ hkn)
      · exact .inr ⟨n,Nat.lt_succ_self _,hs,le_of_not_gt hn⟩
    · exact .inr ⟨u,Nat.lt_succ_of_lt hu,hs,ht⟩

def PrefixBounds (h : ℕ → Setoid Ω) (A : ℕ → Ω → Prop) (p : ℕ → ℚ) : Prop :=
  (∀ x, V h A δ 0 x ≤ initialCost p ∧ V h A δ 0 x < 1) ∧
  (∀ u x y, (h u).r x y → V h A δ u x = V h A δ u y) ∧
  (∀ u x, avg (h u) (V h A δ (u+1)) x ≤ δ (u+1) * V h A δ u x) ∧
  (∀ u x, V h A δ u x < 1 →
    avg (h u) (ind (fun y => 1 ≤ V h A δ (u+1) y)) x ≤ δ (u+1)) ∧
  (∀ i ∈ ({1,2,3} : Finset ℕ), ∀ x, A i x → 1 ≤ V h A δ (i+1) x ∧
      ∃ u ≤ i, (∀ k ≤ u, V h A δ k x < 1) ∧ 1 ≤ V h A δ (u+1) x)

theorem from_entry (h : ℕ → Setoid Ω) (A : ℕ → Ω → Prop) (p : ℕ → ℚ)
    (hzero : h 0 = ⊤) (refines : ∀ u, h (u+1) ≤ h u)
    (meas : ∀ i ∈ ({1,2,3} : Finset ℕ), ∀ x y, (h (i+1)).r x y → (A i x ↔ A i y))
    (hp : ∀ i ∈ ({1,2,3} : Finset ℕ), prob (A i) ≤ p i)
    (hcost : initialCost p < 1) : PrefixBounds h A p := by
  have hinit : ∀ x, V h A δ 0 x ≤ initialCost p := by
    intro x
    apply initial h A δ δ_pos p x
    intro i hi
    rw [hzero, avg_prob]
    exact hp i hi
  refine ⟨fun x => ⟨hinit x, lt_of_le_of_lt (hinit x) hcost⟩,
    fun u _ _ hxy => adapted h A u hxy, tower h A δ refines δ_pos,
    crossing h A δ refines δ_pos, ?_⟩
  intro i hi x hx
  have hf := forced h A δ δ_pos i x hi (meas i hi) hx
  exact ⟨hf, first_cross (v := fun k => V h A δ k x) (lt_of_le_of_lt (hinit x) hcost) hf⟩

variable {Z B R S : Type}
  (z : Ω → Z) (batch : Ω → B) (r : Ω → R) (s : Ω → S)
  (e₁ : Z → B → Prop) (e₂ : Z → B → R → Prop) (e₃ : Z → B → R → S → Prop)
  (p : ℕ → ℚ) (lock sample batchError : Ω → Prop) (fold : ℕ → Ω → Prop)
  (σ e Q : ℚ) (b : ℕ → ℚ)

/-- A.4 with the concrete four prefixes. The event arguments encode
the all-replies predicates of A.3. The three entry bounds and the local
estimates are the inputs from the preceding parts of Appendix A. -/
theorem appendixA4
    (hp : ∀ i ∈ ({1,2,3} : Finset ℕ), prob (events z batch r s e₁ e₂ e₃ i) ≤ p i)
    (hcost : initialCost p < 1)
    (loc : Local (history z batch r s) (events z batch r s e₁ e₂ e₃)
      lock sample batchError fold σ e Q b) :
    let h := history z batch r s
    let A := events z batch r s e₁ e₂ e₃
    PrefixBounds h A p ∧ Five h A lock sample batchError fold σ e Q b := by
  intro h A
  have hf := refinements z batch r s
  have hm := measurable z batch r s e₁ e₂ e₃
  exact ⟨from_entry h A p (history_zero ..) hf hm hp hcost,
    five h A lock sample batchError fold σ e Q b hf hm loc⟩

/-- The same statement using one of the checked integer triples.
The weighted p_i inequalities remain explicit and reproducible. -/
theorem certified_prefix {w : Caps} (hw : w ∈ caps) (hwgt : Fits p w)
    (hp : ∀ i ∈ ({1,2,3} : Finset ℕ), prob (events z batch r s e₁ e₂ e₃ i) ≤ p i)
    (loc : Local (history z batch r s) (events z batch r s e₁ e₂ e₃)
      lock sample batchError fold σ e Q b) :
    let h := history z batch r s
    let A := events z batch r s e₁ e₂ e₃
    PrefixBounds h A p ∧ Five h A lock sample batchError fold σ e Q b :=
  appendixA4 z batch r s e₁ e₂ e₃ p lock sample batchError fold σ e Q b hp (feasible hw hwgt) loc

end CST2.Adaptive
#print axioms CST2.Adaptive.avg_prob
#print axioms CST2.Adaptive.adapted
#print axioms CST2.Adaptive.first_cross
#print axioms CST2.Adaptive.from_entry
#print axioms CST2.Adaptive.appendixA4
#print axioms CST2.Adaptive.certified_prefix
