import V17Local

/-! An explicit optimization rule for the prefix process. Its state is
a strictly positive subprobability. The mean log weight of a fixed
witness is nonpositive and starts at least at minus the log universe
bound. On an empty witness this potential is defined to be zero. -/
open Finset Real
open scoped Classical
noncomputable section
namespace CST2.V17Prior
open V17Core
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

def start (X : Type) [Fintype X] [Nonempty X] : Prior X where
  val _ := 1 / (Fintype.card X:ℝ)
  pos _ := one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  total := by
    have h : 0 < (Fintype.card X:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ h.ne']

variable {X B Y : Type} [Fintype X] [Fintype B] [Fintype Y]
    {e : V16Lists.Cost} {q : ℕ} (M : Model X B Y e q)

def next {ε : ℝ} (he : 0 < ε) (v : Prior X) (_i : Fin e.n)
    (j : Fin e.m) (b : B) (y : Y) : Prior X :=
  Classical.choose (V17Local.update M v b y j ε he)

def test (v : Prior X) (_i : Fin e.n) (_j : Fin e.m) (b : B) (y : Y) : ℝ :=
  M.Z b y v.val

def value (R : Finset X) (v : Prior X) := (∑ x ∈ R, log (v.val x))/(R.card:ℝ)

theorem nonpos (R : Finset X) (v : Prior X) : value R v ≤ 0 := by
  apply div_nonpos_of_nonpos_of_nonneg _ (Nat.cast_nonneg _)
  apply sum_nonpos
  intro x _
  have hx : v.val x ≤ 1 :=
    (single_le_sum (f:=v.val) (fun z _ => (v.pos z).le) (mem_univ x)).trans v.total
  exact log_nonpos (v.pos x).le hx

include M in
theorem initial [Nonempty X] (R : Finset X) (hq : 1 ≤ q) :
    -(e.x:ℝ) * log q ≤ value R (start X) := by
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hs : log (Fintype.card X) ≤ (e.x:ℝ) * log q := by
    rw [← log_pow]
    apply log_le_log (Nat.cast_pos.mpr Fintype.card_pos)
    exact_mod_cast M.size
  rcases Nat.eq_zero_or_pos R.card with hr|hr
  · simp only [value,hr,Nat.cast_zero,div_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (log_nonneg hq')
  have hc : 0 < (R.card:ℝ) := Nat.cast_pos.mpr hr
  simp only [value,start,one_div,log_inv,sum_const,nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ hc.ne',neg_mul]
  exact neg_le_neg hs

theorem step {ε : ℝ} (he : 0 < ε) (v : Prior X) (i : Fin e.n) (j : Fin e.m)
    (b : B) (y : Y) (R : Finset X) (hR : M.ok R)
    (hj : (R.filter (M.hit b y)).card = j.val+1) :
    let p := ((j.val:ℝ)+1)/e.m
    0 < test M v i j b y ∧
      ((e.s:ℝ)*(p-e.b/(e.m:ℝ)) - ((e.s:ℝ)+1)*M.fee b R)*log q ≤
        p*(log (test M v i j b y) - ((e.s:ℝ)+1)*log p) +
        ((e.s:ℝ)+1)*(p + (value R (next M he v i j b y) - value R v) + ε) := by
  have diff (u : Prior X) :
      value R u - value R v = (∑ x ∈ R, log (u.val x / v.val x))/(e.m:ℝ) := by
    unfold value
    rw [M.card R hR,← sub_div,← sum_sub_distrib]
    exact congrArg (fun z => z / (e.m:ℝ))
      (sum_congr rfl fun x _ => (log_div (u.pos x).ne' (v.pos x).ne').symm)
  dsimp only
  rw [diff]
  exact Classical.choose_spec (V17Local.update M v b y j ε he) R hR hj

end CST2.V17Prior
