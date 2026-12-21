import V17RowSlice

/-! Average the three finite cap inequalities against independent
ordered samples. This form handles repeated messages without a
full-rank assumption on the support. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.V17Row
open V16Tail ProductAverage
set_option maxHeartbeats 2700000
set_option maxRecDepth 7000
open V16Lists V17Core Real

variable {X : Type} [Fintype X]

theorem integrate (u : X → ℝ) (hn : ∀ x, 0 ≤ u x) (hs : ∑ x, u x = 1)
    {v : X → ℝ} {c : ℝ} (h : ∀ x, 0 < u x → c ≤ v x) :
    c ≤ ∑ x, u x * v x := by
  calc
    c = (∑ x, u x) * c := by rw [hs,one_mul]
    _ ≤ _ := by
      rw [sum_mul]
      apply sum_le_sum
      intro x _
      rcases (hn x).eq_or_lt with he|he
      · rw [← he,zero_mul,zero_mul]
      exact mul_le_mul_of_nonneg_left (h x he) he.le

variable {F : Type} [Field F] [Fintype F] {a : Sheet}
    {x : Fin a.n → F} {r : Row F a.n a.d} {y : F}
    {p f : ℝ} {m : (Fin a.k → F) → ℝ}
    (ok : Ready a) (s : Slice (admissible a) (response a x r y) (fee a x r) p f m)

def dup {K : Type} (u v : K) := v = u

def loss (a : Sheet) (x : Fin a.n → F) (r : Row F a.n a.d)
    (u v w : Fin a.k → F) : ℝ :=
  (2 - (if dup u v then 1 else 0) -
    (if same a x r u v then 3*(beta a:ℝ) else 0)) - (if missed u v w then 1 else 0)

include s ok in
theorem estimate :
    2 * (p - a.p.b/(a.p.m:ℝ)) - 3*f ≤
    p * (∑ u, m u * ∑ v, m v * ∑ w, m w * loss a x r u v w) := by
  have hm := s.total
  have comm (k : (Fin a.k → F) → ℝ) :
      p * (∑ u, m u * k u) = ∑ u, m u * (p * k u) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [comm]
  refine integrate m s.nonneg hm ?_
  intro u _
  have hdup := small s (dup u) (fun R _ => (single R _ u fun _ hw => hw).trans ok.table.1.b)
  have hco := coincidence ok s u
  let penalty := fun v => (if dup u v then (1:ℝ) else 0) +
    (if same a x r u v then 3*(beta a:ℝ) else 0)
  have hpen : p * (∑ v, m v * penalty v) ≤ a.p.b / (a.p.m:ℝ) + 3*f := by
    have eq : (∑ v, m v * penalty v) = (∑ v, if dup u v then m v else 0) +
        3*(beta a:ℝ)*(∑ v, if same a x r u v then m v else 0) := by
      rw [mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      unfold penalty
      split <;> split <;> ring
    rw [eq]
    linarith only [hdup,hco]
  rw [comm]
  calc
    _ ≤ ∑ v, m v * (p*(2-penalty v) - a.p.b/(a.p.m:ℝ)) := by
      simp only [mul_sub,sum_sub_distrib,← sum_mul,hm,one_mul]
      rw [show (∑ v, m v * (p * penalty v)) = p * (∑ v, m v * penalty v) from (comm penalty).symm]
      linarith only [hpen]
    _ ≤ _ := by
      apply sum_le_sum
      intro v _
      apply mul_le_mul_of_nonneg_left _ (s.nonneg v)
      have ht := small s (missed u v) (cap_line ok u v)
      have eq : (∑ w, m w * loss a x r u v w) =
          (2-penalty v) - (∑ w, if missed u v w then m w else 0) := by
        calc
          _ = (∑ w, m w * (2-penalty v)) - (∑ w, if missed u v w then m w else 0) := by
            rw [← sum_sub_distrib]
            refine sum_congr rfl fun w _ => ?_
            unfold loss penalty
            split_ifs <;> ring
          _ = _ := by rw [← sum_mul,hm,one_mul]
      rw [eq,mul_sub p (2-penalty v)]
      exact sub_le_sub_left ht _

end CST2.V17Row
