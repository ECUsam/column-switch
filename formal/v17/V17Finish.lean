import V17Round
import Mathlib.Tactic.Ring

/-! Remove the smoothing term before rounding the three logarithms.
No limiting regularity of the chosen prior is needed. -/
noncomputable section
namespace CST2.V17Finish
open V16Lists
set_option maxHeartbeats 3000000

theorem vanish {a b c : ℝ} (hc : 0 < c)
    (h : ∀ ε : ℝ, 0 < ε → a ≤ b + c * ε) : a ≤ b := by
  by_contra! gt
  have hpos := div_pos (half_pos (sub_pos.mpr gt)) hc
  have z := h _ hpos
  rw [mul_div_cancel₀ _ hc.ne'] at z
  linarith only [z,gt]

theorem balance {s r m x n b w f Q C B V : ℝ} (hr : 0 < r) (hn : 0 < n) (hm : 0 < m)
    (h : ∀ ε : ℝ, 0 < ε →
      (s * (w - n * (b/m)) - r*f)*Q ≤ w*C + B + r*w*V + r*(w + x*Q + n*ε)) :
    w * (s/r*Q - C/r - 1 - V) ≤ (x + s*b*n/(r*m) + f)*Q + B/r := by
  have z : (s * (w - n * (b/m)) - r*f)*Q ≤ w*C + B + r*w*V + r*(w + x*Q) := by
    apply vanish (mul_pos hr hn)
    intro ε he
    rw [add_assoc (w*C+B+r*w*V),mul_assoc r n ε,← mul_add]
    exact h ε he
  field_simp at z ⊢
  linarith only [z]

theorem entropy (e : Cost) (W penalty : ℚ) (q : ℕ)
    (hn : 0 < e.n) (hm : 0 < e.m) (hs : 0 < e.s) (hc : 1 ≤ e.c)
    (hw : 0 ≤ W) (hp : 0 ≤ penalty) (hq : 2^309 < q^5)
    (h : 0 < W → ∀ ε : ℝ, 0 < ε →
      (e.s * ((W:ℝ) - e.n * (e.b/(e.m:ℝ))) - ((e.s:ℝ)+1) * penalty) * Real.log q ≤
        (W:ℝ)*Real.log ((e.c:ℝ)*e.m) + Real.log ((e.n:ℝ)*2^160) +
          ((e.s:ℝ)+1)*(W:ℝ)*Real.log (((e.s:ℝ)+1)*e.n/((e.s:ℝ)*(W:ℝ))) +
          ((e.s:ℝ)+1)*((W:ℝ) + (e.x:ℝ)*Real.log q + (e.n:ℝ)*ε)) :
    V16Lists.entropy e W penalty := by
  rcases hw.eq_or_lt with hzero|hW
  · intro u v w _ _ _
    rw [← hzero,zero_mul]
    unfold right
    positivity
  apply V17Round.entropy e W penalty q hn hm hs hc hw hp hq
  dsimp only
  rw [Nat.cast_succ]
  exact balance (by positivity) (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hm) (h hW)

end CST2.V17Finish
