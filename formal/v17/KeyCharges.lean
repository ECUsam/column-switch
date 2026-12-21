import Potential
import Prefix

/-!
Appendix A.4. Conditional charges at the five switch keys. A failure
probability is an average over completions of the current history.
The fifth key tests the final reply. No new potential is used there.
-/
open Finset
noncomputable section
namespace CST2.Charges
open Filtration Potential

def μ : ℚ := 1 / 2^129

/-- The four scheduled values. Extend by the last value outside 1,...,4
to keep every product in the generic potential strictly positive. -/
def δ : ℕ → ℚ
  | 1 => 11/16 * μ
  | 2 => 32 * μ
  | _ => 9/16 * μ

theorem δ_pos : ∀ j, 0 < δ j
  | 0 => by decide +kernel
  | 1 => by decide +kernel
  | 2 => by decide +kernel
  | _ + 3 => by
    change 0 < 9/16 * μ
    decide +kernel

variable {Ω : Type} [Fintype Ω]
  (h : ℕ → Setoid Ω) (A : ℕ → Ω → Prop)

/-- At the first four keys the ordinary local failure and a crossing
can be correlated arbitrarily within the same history. -/
def charged (u : ℕ) (P : Ω → Prop) : Ω → Prop :=
  fun y => P y ∨ 1 ≤ V h A δ (u+1) y

theorem add_crossing (refines : ∀ u, h (u+1) ≤ h u)
    (u : ℕ) (P : Ω → Prop) (x : Ω) (r : ℚ)
    (hlt : V h A δ u x < 1) (hp : avg (h u) (ind P) x ≤ r) :
    avg (h u) (ind (charged h A u P)) x ≤ r + δ (u+1) :=
  (Prefix.avg_union_le (h u) P _ x).trans
    (add_le_add hp (crossing h A δ refines δ_pos u x hlt))

/-- Once the event has been decided, a surviving history cannot
belong to it. This supplies the premise of each local fold bound. -/
theorem outside (meas : ∀ i ∈ ({1,2,3} : Finset ℕ), ∀ x y,
    (h (i+1)).r x y → (A i x ↔ A i y)) (i : ℕ) (hi : i ∈ ({1,2,3} : Finset ℕ))
    (x : Ω) (hlt : V h A δ (i+1) x < 1) : ¬ A i x :=
  fun hx => hlt.not_ge (forced h A δ δ_pos i x hi (meas i hi) hx)

variable (lock sample batch : Ω → Prop) (fold : ℕ → Ω → Prop)
  (σ e Q : ℚ) (b : ℕ → ℚ)

/-- The local estimates from A.2 and A.3 are inputs. The old sample and
the batch error are separately bounded at the same history. Fold i is
only required to satisfy its estimate outside the exceptional event A i. -/
def Local : Prop :=
  (∀ x, V h A δ 0 x < 1 → avg (h 0) (ind lock) x ≤ σ) ∧
  (∀ x, V h A δ 1 x < 1 → avg (h 1) (ind sample) x ≤ e) ∧
  (∀ x, V h A δ 1 x < 1 → avg (h 1) (ind batch) x ≤ 28 / Q) ∧
  (∀ i ∈ ({1,2,3} : Finset ℕ), ∀ x, V h A δ (i+1) x < 1 →
    ¬ A i x → avg (h (i+1)) (ind (fold i)) x ≤ b i)

/-- Equation (switch-charges) in the order of fresh keys, for each
fixed history separately. The sample space can include the actual final
challenge as a coordinate that is still hidden at history 4. -/
def Five : Prop :=
  (∀ x, V h A δ 0 x < 1 →
    avg (h 0) (ind (charged h A 0 lock)) x ≤ σ + δ 1) ∧
  (∀ x, V h A δ 1 x < 1 →
    avg (h 1) (ind (charged h A 1 (fun y => sample y ∨ batch y))) x ≤ e + 28 / Q + δ 2) ∧
  (∀ x, V h A δ 2 x < 1 →
    avg (h 2) (ind (charged h A 2 (fold 1))) x ≤ b 1 + δ 3) ∧
  (∀ x, V h A δ 3 x < 1 →
    avg (h 3) (ind (charged h A 3 (fold 2))) x ≤ b 2 + δ 4) ∧
  (∀ x, V h A δ 4 x < 1 →
    avg (h 4) (ind (fold 3)) x ≤ b 3)

/-- Derive all five charges without independence of local failures.
The histories may stay constant from time four on, as in Prefix.history.
Only the first four keys use the crossing bound. -/
theorem five (refines : ∀ u, h (u+1) ≤ h u)
    (meas : ∀ i ∈ ({1,2,3} : Finset ℕ), ∀ x y, (h (i+1)).r x y → (A i x ↔ A i y))
    (loc : Local h A lock sample batch fold σ e Q b) :
    Five h A lock sample batch fold σ e Q b := by
  obtain ⟨hl,hs,hb,hf⟩ := loc
  have safe : ∀ i ∈ ({1,2,3} : Finset ℕ), ∀ x, V h A δ (i+1) x < 1 →
      avg (h (i+1)) (ind (fold i)) x ≤ b i :=
    fun i hi x hx => hf i hi x hx (outside h A meas i hi x hx)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact fun x hx => add_crossing h A refines 0 lock x σ hx (hl x hx)
  · intro x hx
    exact add_crossing h A refines 1 (fun y => sample y ∨ batch y) x (e + 28 / Q) hx
      ((Prefix.avg_union_le (h 1) sample batch x).trans (add_le_add (hs x hx) (hb x hx)))
  · exact fun x hx => add_crossing h A refines 2 (fold 1) x (b 1) hx (safe 1 (by simp) x hx)
  · exact fun x hx => add_crossing h A refines 3 (fold 2) x (b 2) hx (safe 2 (by simp) x hx)
  · exact safe 3 (by simp)

end CST2.Charges
#print axioms CST2.Charges.δ_pos
#print axioms CST2.Charges.add_crossing
#print axioms CST2.Charges.outside
#print axioms CST2.Charges.five
