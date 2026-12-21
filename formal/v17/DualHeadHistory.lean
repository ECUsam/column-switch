import DualHeadCount

/-! Local charges from two separate pre-key histories. Fix the table
before drawing anchors. Require only that the four declarations be
fixed in the possibly finer history immediately before projection.
They may depend on arbitrary additional observations between keys. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.DualHeadHistory
open DualHead DualHeadCount Tensor Filtration
set_option maxHeartbeats 4000000
set_option maxRecDepth 9000

variable {Ω F K N : Type} [Fintype Ω] [Field F] [Field K] [Algebra F K]
  [Fintype F] [Fintype K] [Fintype N] {p : ℕ}

section Abstract
variable {R S : Setoid Ω} {x : Ω}

theorem one {A : Type} [Fintype A] (event : Ω → Prop) (s : Finset A)
    (f : Ω → A) (h : ∀ i, avg R (ind fun y => f y = i) x ≤ 1 / Fintype.card A)
    (sub : ∀ y, R.r x y → event y → f y ∈ s) :
    avg R (ind event) x ≤ (s.card : ℚ) / Fintype.card A := by
  refine le_trans ?_ (GateCharge.hit R x s f _ h)
  apply avg_mono
  intro y hy
  by_cases hw : event y
  · simp [ind, hw, sub y hy hw]
  · simp only [ind, ite_eq_right hw]
    split <;> simp

theorem two {A B C : Ω → Prop}
    (hs : S ≤ R) (h : ∀ y, C y → A y ∨ B y)
    (u : avg R (ind A) x ≤ fee budgetA)
    (v : ∀ y, R.r x y → avg S (ind B) y ≤ fee budgetP) :
    avg R (ind C) x ≤ fee budgetA + fee budgetP := by
  have w : avg R (ind B) x ≤ fee budgetP := by
    rw [← avg_tower hs]
    refine le_trans ?_ (avg_const R (fee budgetP) x).le
    exact avg_mono v
  refine le_trans ?_ (add_le_add u w)
  rw [← avg_add]
  apply avg_mono
  intro y _
  by_cases hy : C y
  · rcases h y hy with ha | hb
    · simp only [ind,ite_eq_left hy,ite_eq_left ha]
      split <;> norm_num
    · simp only [ind,ite_eq_left hy,ite_eq_left hb]
      split <;> norm_num
  · simp only [ind,ite_eq_right hy]
    split <;> split <;> norm_num

end Abstract

structure Before (r : Ω → Root F K N 5 14) (o : ∀ y, Opening (r y))
    (R S : Setoid Ω) (x : Ω) (D : N → Word Bool 14 → F)
    (Y : N → Word Bool 5 → F) : Prop where
  draw : HybridHistory.Draw R S x (fun y => (r y).z) (fun y => (o y).w)
  table : ∀ y, R.r x y → (r y).D = D ∧ (r y).Y = Y ∧ (r y).T = 30920
  fixed : ∀ y, R.r x y → ∀ t, S.r y t → (o t).q = (o y).q

variable {r : Ω → Root F K N 5 14} {o : ∀ y, Opening (r y)}
  {R S : Setoid Ω} {x : Ω} {D : N → Word Bool 14 → F} {Y : N → Word Bool 5 → F}

def firstFail (c : Root F K N 5 14) : Prop :=
  ¬ MotherTable.Valid K c.D c.Y c.T (2^40) c.z

def secondFail {c : Root F K N 5 14} (a : Opening c) : Prop :=
  MotherTable.Valid K c.D c.Y c.T (2^40) c.z ∧
  a.w ∈ Coordinates.sampleFailures c.D c.Y c.T a.q₀ a.q

theorem split (c : Root F K N 5 14) (a : Opening c) :
    a.bad (2^40) ↔ firstFail c ∨ secondFail a := by
  unfold Opening.bad firstFail secondFail
  tauto

variable (h : Before r o R S x D Y)
    (hp : p = 2013265921 ∨ p = 2130706433)
    (hf : Fintype.card F = p^2) (hk : Fintype.card K = Fintype.card F ^ 3)
    (hN : Fintype.card N ≤ 65536)
    (hL : ListBound F D 30920 162578044189)
include h hp hf hk hN hL

theorem anchor :
    avg R (ind fun y => firstFail (r y)) x ≤ fee budgetA := by
  refine le_trans (one _ (anchors K D Y) _ h.draw.first ?_)
    (anchor_bound hp hf hk hN hL Y)
  intro y hy he
  obtain ⟨hd,ht,hT⟩ := h.table y hy
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  unfold firstFail at he
  rw [hd,ht,hT] at he
  exact he

theorem projection (y : Ω) (hy : R.r x y) :
    avg S (ind fun t => secondFail (o t)) y ≤ fee budgetP := by
  refine le_trans (one _ (projected D Y (r y).z (o y).q₀ (o y).q) _
    (h.draw.second y hy) ?_)
    (project_bound hp hf hk hN hL Y (r y).z (o y).q₀ (o y).q
      ((o y).A 2) ((o y).A 3) rfl rfl)
  intro t ht he
  obtain ⟨hd,hY,hT⟩ := h.table t (R.trans' hy (h.draw.refines ht))
  have hz : (r t).z = (r y).z := (h.draw.fixed y t ht).symm
  have heq : (o t).q₀ = (o y).q₀ := rfl
  unfold secondFail at he
  rw [hd,hY,hT,hz,h.fixed y hy t ht,heq] at he
  rw [projected, ite_eq_left he.1]
  exact he.2

theorem bound :
    avg R (ind fun y => (o y).bad (2^40)) x < (7281:ℚ)/(10^9 * 2^128) := by
  refine lt_of_le_of_lt ?_ margin.1
  exact two h.draw.refines (fun y => (split (r y) (o y)).mp)
    (anchor h hp hf hk hN hL) (projection h hp hf hk hN hL)

end CST2.DualHeadHistory
