import HybridLocal
import GateCharge

/-! A two-stage draw on each pre-anchor history. Uniform atom bounds are
needed only in the current fiber and its refinements. A continuation may
depend on the anchors. This does not justify charging a history selected
after seeing the second draw. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.HybridHistory
open Filtration
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

variable {Ω A B : Type} [Fintype Ω] [Fintype A] [Fintype B]
    {R S : Setoid Ω} {x : Ω} {a : Ω → A} {b : Ω → B}

structure Draw (R S : Setoid Ω) (x : Ω) (a : Ω → A) (b : Ω → B) : Prop where
  refines : S ≤ R
  fixed : ∀ y z, S.r y z → a y = a z
  first : ∀ i, avg R (ind fun y => a y = i) x ≤ 1 / Fintype.card A
  second : ∀ y, R.r x y → ∀ j, avg S (ind fun z => b z = j) y ≤ 1 / Fintype.card B

theorem atom (h : Draw R S x a b) (v : A × B) :
    avg R (ind fun y => (a y,b y) = v) x ≤ 1 / Fintype.card (A × B) := by
  rcases v with ⟨i,j⟩
  have nn : 0 ≤ 1 / (Fintype.card B : ℚ) := div_nonneg zero_le_one (Nat.cast_nonneg _)
  calc
    _ = avg R (avg S (ind fun z => (a z,b z) = (i,j))) x :=
      (avg_tower h.refines _ x).symm
    _ ≤ avg R (fun y => 1 / Fintype.card B * ind (fun z => a z = i) y) x := by
      apply avg_mono
      intro y hy
      by_cases he : a y = i
      · rw [show ind (fun z => a z = i) y = 1 from ite_eq_left he, mul_one]
        refine le_trans ?_ (h.second y hy j)
        apply avg_mono
        intro z hz
        simp [ind, ← h.fixed y z hz, he]
      · rw [show ind (fun z => a z = i) y = 0 from ite_eq_right he, mul_zero]
        refine le_trans ?_ (avg_const S 0 y).le
        apply avg_mono
        intro z hz
        simp [ind, ← h.fixed y z hz, he]
    _ ≤ 1 / (Fintype.card B : ℚ) * (1 / Fintype.card A) := by
      rw [avg_mul]
      exact mul_le_mul_of_nonneg_left (h.first i) nn
    _ = _ := by rw [Fintype.card_prod, Nat.cast_mul, div_mul_div_comm, one_mul, mul_comm]

theorem contained (h : Draw R S x a b) (bad : Ω → Prop) (s : Finset (A × B))
    (hb : ∀ y, R.r x y → bad y → (a y,b y) ∈ s) :
    avg R (ind bad) x ≤ s.card / (Fintype.card (A × B) : ℚ) := by
  refine le_trans ?_ (GateCharge.hit R x s (fun y => (a y,b y)) _ (atom h))
  apply avg_mono
  intro y hy
  by_cases hw : bad y
  · simp [ind,hw,hb y hy hw]
  · simp only [ind, ite_eq_right hw]
    split <;> simp

theorem scaled {n d : ℕ} (h : Draw R S x a b) (bad : Ω → Prop) (s : Finset (A × B))
    (hb : ∀ y, R.r x y → bad y → (a y,b y) ∈ s)
    (hd : 0 < d) (hc : d * s.card < n * Fintype.card (A × B)) :
    avg R (ind bad) x < (n : ℚ) / d := by
  have ht : 0 < Fintype.card (A × B) := Nat.pos_of_ne_zero (by
    intro he
    rw [he, mul_zero] at hc
    exact Nat.not_lt_zero _ hc)
  refine lt_of_le_of_lt (contained h bad s hb) ?_
  apply (div_lt_div_iff₀ (Nat.cast_pos.mpr ht) (Nat.cast_pos.mpr hd)).mpr
  rw [mul_comm]
  exact_mod_cast hc

theorem room {p : ℕ} (hp : p = 2013265921 ∨ p = 2130706433) :
    (7281:ℚ) / (10^9 * 2^128) ≤ HybridLocal.beta p .hybrid := by
  rcases hp with rfl | rfl <;> decide +kernel

end CST2.HybridHistory
