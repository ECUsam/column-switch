import ComposeRead

open Finset
noncomputable section
namespace RationalSwitch.Compose.Head
open Numeric

def q (k : Bool) : ℕ := (if k then 2130706433 else 2013265921)^2
def n (l : Bool) : ℕ := if l then 98304 else 131072
def T (l : Bool) : ℕ := if l then 37100 else 42200
def L (l : Bool) : ℕ := if l then 6802001278786 else 8248225287196
def m : ℕ := 2^40

def divis (k l : Bool) (projection : Bool) : ℕ :=
  let f := q k
  let K := f^3
  let c := f - (n l - T l)
  if projection then c * f^4 * K * K
  else c^3 * (K^2 * m * (m-1) * (m-n l))

def numer (k l : Bool) (projection : Bool) : ℕ :=
  let f := q k
  let K := f^3
  let c := f - (n l - T l)
  let J := f * L l / c
  if projection then (2*J+m)*c*f^4*K + L l*f*K^2 + 2*L l*f^6
  else (5+14)^2 * Nat.choose J 2 * m * (m-1) * (m-n l) * c^3 +
    14^2 * (f^2 * L l)^3

theorem params (k l : Bool) :
    2 ≤ n l ∧ L l < q k ∧ n l - T l < q k := by
  cases k <;> cases l <;> decide +kernel

set_option maxRecDepth 4000 in
theorem scales (k l d : Bool) :
    0 < divis k l d ∧ (numer k l d : ℚ) / divis k l d =
      stageRate k l false (if d then .projection else .anchor) := by
  unfold numer
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  cases k <;> cases l <;> cases d <;> decide +kernel

theorem normalize (k l d c : Bool) {bad total : ℕ}
    (h : divis k l d * bad ≤ numer k l d * total) :
    (bad : ℚ) ≤ total * stageRate k l c (if d then .projection else .anchor) := by
  obtain ⟨hp, eq⟩ := scales k l d
  have he : (numer k l d : ℚ) / divis k l d =
      stageRate k l c (if d then .projection else .anchor) := by
    cases d <;> exact eq
  rw [← he, ← mul_div_assoc, le_div_iff₀ (Nat.cast_pos.mpr hp), mul_comm,
    mul_comm (total : ℚ)]
  exact_mod_cast h

open scoped Classical

/-- An address may contain arbitrary unused bits in addition to a full
uniform field sample. A single bad set must cover every continuation. -/
theorem ordinary {I O C X M Y D Z : Type} [DecidableEq I]
    [Fintype Y] [Fintype D] [Fintype Z] {k l c : Bool}
    {r : Y → Trace I O C X M} {h : Y → History I} {i : I}
    (d : Bool) (one : fixed r i (if d then .projection else .anchor))
    (reached : ∀ a, i ∈ (h a).keys)
    (split : Y ≃ D × Z) (S : Finset D)
    (dominates : ∀ a, (r a).fault i → (split a).1 ∈ S)
    (small : divis k l d * S.card ≤ numer k l d * Fintype.card D) :
    ReadLaw k l c r h i := by
  refine .ordinary _ (by cases d <;> simp) one reached ?_
  let f := fun a => flag ((r a).fault i)
  have hs : ∑ a, f a ≤ ((S ×ˢ (univ : Finset Z)).card : ℚ) := by
    rw [← Equiv.sum_comp split.symm f]
    calc
      _ ≤ ∑ u : D × Z, if u ∈ S ×ˢ (univ : Finset Z) then (1:ℚ) else 0 := by
        apply sum_le_sum
        intro u _
        by_cases hu : (r (split.symm u)).fault i
        · have hmem := dominates _ hu
          rw [Equiv.apply_symm_apply] at hmem
          simp [f, flag, hu, hmem]
        · simp only [f, flag, hu, ite_false]
          split <;> norm_num
      _ = _ := by rw [sum_boole, filter_mem_eq_inter, univ_inter]
  refine hs.trans ?_
  rw [card_product, card_univ, Fintype.card_congr split, Fintype.card_prod,
    Nat.cast_mul, Nat.cast_mul, mul_right_comm (Fintype.card D : ℚ)]
  exact mul_le_mul_of_nonneg_right (normalize k l d c small) (Nat.cast_nonneg _)

end RationalSwitch.Compose.Head
