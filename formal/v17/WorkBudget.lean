import PrefixBudget
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Appendix B.5. Shared path budget and finite weighted composition.
The bounds supplied for the constituent events refer to the same simulated
path law. The independent-stream specialization needs no coupling charge. -/
open Finset
noncomputable section
namespace CST2.WorkBudget

set_option maxHeartbeats 2400000

def K : ℚ := 2^128
def H : ℚ := 2^64
def C : ℚ := 2^256
def V : ℚ := 2^1344
def zeta (t : ℕ) : ℚ := ((t : ℚ)-1)/(V*C)
def a (t : ℕ) : ℚ := ((t : ℚ)+1)/(2*C*(1-zeta t))
def b (t : ℕ) (ξ : ℚ) : ℚ := ξ*(1+H*t)/C

def tree (M N U : ℕ) : ℚ :=
  ((M.choose 2 : ℚ) + (M : ℚ) * ((N:ℚ) + U))/C
def sponge (t P : ℕ) : ℚ := (P:ℚ)*((P:ℚ)+1)/(2*C*(1-zeta t))

theorem posC : 0 < C := by decide +kernel
theorem posVC : 0 < V*C := by decide +kernel
theorem posK : 0 < K := by decide +kernel

theorem zeta_bounds {t : ℕ} (ht : 1 ≤ t) (htK : t ≤ 2^128) :
    0 ≤ zeta t ∧ zeta t < 1 := by
  unfold zeta
  obtain ht' : (1:ℚ) ≤ t := by exact_mod_cast ht
  have ht'K : (t:ℚ) ≤ K := by unfold K; exact_mod_cast htK
  refine ⟨div_nonneg (sub_nonneg.mpr ht') posVC.le, ?_⟩
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (sub_le_sub_right ht'K 1) posVC.le)
    (by decide +kernel : (K-1)/(V*C) < 1)

theorem denom_pos {t : ℕ} (ht : 1 ≤ t) (htK : t ≤ 2^128) :
    0 < 2*C*(1-zeta t) :=
  mul_pos (mul_pos (by decide +kernel) posC) (sub_pos.mpr (zeta_bounds ht htK).2)

theorem b_nonneg (t : ℕ) {ξ : ℚ} (hx : 0 ≤ ξ) : 0 ≤ b t ξ :=
  div_nonneg (mul_nonneg hx (add_nonneg zero_le_one
    (mul_nonneg (by decide +kernel : (0 : ℚ) ≤ H) (Nat.cast_nonneg _)))) posC.le

/-- The cross term is paid out of the unused portion of the same
quadratic budget. -/
theorem pairs (M x R : ℕ) (h : M + x = R) :
    (M.choose 2 : ℚ) + (M:ℚ)*x = (R.choose 2 : ℚ) - (x.choose 2 : ℚ) := by
  subst R
  rw [Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_add]
  ring

/-- Shared numerator with normalized denominator 2C(1-zeta). -/
theorem numerator {M N U P x R t : ℕ} (h : M + x = R) (hn : N ≤ P)
    (hx : P + U ≤ x) (ht : R ≤ t) :
    2 * ((M.choose 2 : ℚ) + (M:ℚ) * ((N:ℚ)+U)) + (P:ℚ)*((P:ℚ)+1)
      ≤ (R:ℚ)*((t:ℚ)+1) := by
  have hnx : (N:ℚ) + U ≤ x := by exact_mod_cast (show N + U ≤ x by omega)
  have hpx : (P:ℚ) ≤ x := by exact_mod_cast (show P ≤ x by omega)
  have hxr : (x:ℚ) ≤ R := by exact_mod_cast (show x ≤ R by omega)
  have hrt : (R:ℚ) ≤ t := by exact_mod_cast ht
  calc
    _ ≤ 2 * ((M.choose 2 : ℚ) + (M:ℚ)*x) + (x:ℚ)*((x:ℚ)+1) :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add_right
        (mul_le_mul_of_nonneg_left hnx (Nat.cast_nonneg M)) _) (by decide +kernel))
        (mul_le_mul hpx (add_le_add_left hpx _) (add_nonneg (Nat.cast_nonneg _) zero_le_one)
          (Nat.cast_nonneg _))
    _ = (R:ℚ)*((R:ℚ)-1) + 2*x := by
      rw [pairs M x R h, Nat.cast_choose_two, Nat.cast_choose_two]
      ring
    _ ≤ _ := by linarith only [hxr, mul_le_mul_of_nonneg_left hrt (Nat.cast_nonneg R)]

theorem shared {M N U P R t : ℕ} (ht : 1 ≤ t) (htK : t ≤ 2^128)
    (hn : N ≤ P) (hc : M + P + U ≤ R) (hr : R ≤ t) :
    tree M N U + sponge t P ≤ (R:ℚ)*a t := by
  let x := R-M
  have h := numerator (x:=x) (M:=M) (U:=U) (R:=R) (by unfold x; omega) hn
    (by unfold x; omega) hr
  have hd := denom_pos ht htK
  have hden : 2*C*(1-zeta t) ≤ 2*C := mul_le_of_le_one_right
    (mul_nonneg (by decide +kernel) posC.le)
    (sub_le_self _ (zeta_bounds ht htK).1)
  let v : ℚ := M.choose 2 + (M:ℚ)*((N:ℚ)+U)
  have hv : 0 ≤ v := add_nonneg (Nat.cast_nonneg _) (mul_nonneg
    (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  calc
    _ = (2*v)/(2*C) + sponge t P := by
      rw [mul_div_mul_left _ _ (by decide +kernel : (2:ℚ) ≠ 0)]
      rfl
    _ ≤ (2*v)/(2*C*(1-zeta t)) + sponge t P :=
      add_le_add_left (div_le_div_of_nonneg_left
        (mul_nonneg (by decide +kernel) hv) hd hden) _
    _ ≤ _ := by
      unfold sponge a
      rw [← add_div, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right h hd.le

theorem path {t D M N U P : ℕ} {α β ξ : ℚ} (ht : 1 ≤ t) (htK : t ≤ 2^128)
    (_ha : 0 ≤ α) (hb : 0 ≤ β) (hx : 0 ≤ ξ) (hn : N ≤ P)
    (hc : M + P + U + D ≤ t) :
    tree M N U + sponge t P + (α * D + (β + b t ξ) * N)
      ≤ t * max α (β + a t + b t ξ) := by
  let R := t-D
  have hr : M + P + U ≤ R := by unfold R; omega
  have hnr : (N:ℚ) ≤ R := by exact_mod_cast (show N ≤ R by omega)
  have hRD : (D:ℚ) + R = t := by exact_mod_cast (show D + R = t by unfold R; omega)
  have hw := shared ht htK hn hr (show R ≤ t by unfold R; omega)
  have hl := mul_le_mul_of_nonneg_left hnr (add_nonneg hb (b_nonneg t hx))
  let u := max α (β + a t + b t ξ)
  have hu : α ≤ u := le_max_left _ _
  have hv : β + a t + b t ξ ≤ u := le_max_right _ _
  calc
    _ ≤ (D:ℚ)*α + (R:ℚ)*(β + a t + b t ξ) := by linarith only [hw,hl]
    _ ≤ (D:ℚ)*u + (R:ℚ)*u := add_le_add
      (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg D))
      (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg R))
    _ = _ := by rw [← add_mul, hRD]

variable {Ω : Type} [Fintype Ω] {t : ℕ} {α β ξ pset loss : ℚ}

/-- Averaging the shared-budget inequality permits fully correlated
adaptive counts and an arbitrary law of the simulated path. -/
theorem composition (p : Ω → ℚ) (D M N U P : Ω → ℕ)
    (hp : ∀ w, 0 ≤ p w) (hp1 : ∑ w, p w = 1) (ht : 1 ≤ t) (htK : t ≤ 2^128)
    (ha : 0 ≤ α) (hb : 0 ≤ β) (hx : 0 ≤ ξ) (hn : ∀ w, N w ≤ P w)
    (hc : ∀ w, M w + P w + U w + D w ≤ t)
    (hl : loss ≤ pset + ∑ w, p w * (tree (M w) (N w) (U w) + sponge t (P w) +
      (α * D w + (β + b t ξ) * N w))) :
    loss ≤ pset + t * max α (β + a t + b t ξ) := by
  refine hl.trans (add_le_add_right ?_ _)
  calc
    _ ≤ ∑ w, p w * (t * max α (β + a t + b t ξ)) :=
      sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (path ht htK ha hb hx (hn w) (hc w)) (hp w)
    _ = _ := by rw [← sum_mul, hp1, one_mul]

theorem independent (p : Ω → ℚ) (D M N U P : Ω → ℕ)
    (hp : ∀ w, 0 ≤ p w) (hp1 : ∑ w, p w = 1) (ht : 1 ≤ t) (htK : t ≤ 2^128)
    (ha : 0 ≤ α) (hb : 0 ≤ β) (hx : 0 ≤ ξ) (hn : ∀ w, N w ≤ P w)
    (hc : ∀ w, M w + P w + U w + D w ≤ t)
    (hl : loss ≤ pset + ∑ w, p w * (tree (M w) (N w) (U w) +
      (α * D w + (β + b t ξ) * N w))) :
    loss ≤ pset + t * max α (β + a t + b t ξ) := by
  refine composition p D M N U P hp hp1 ht htK ha hb hx hn hc
    (hl.trans (add_le_add_right (sum_le_sum fun w _ =>
      mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (hp w)) _))
  apply le_add_of_nonneg_right
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg (Nat.cast_nonneg _) zero_le_one)) (denom_pos ht htK).le


theorem a_mono {t u : ℕ} (ht : 1 ≤ t) (hu : u ≤ 2^128) (htu : t ≤ u) :
    a t ≤ a u := by
  have htu' := (Nat.cast_le (α:=ℚ)).mpr htu
  have hz : zeta t ≤ zeta u :=
    div_le_div_of_nonneg_right (sub_le_sub_right htu' 1) posVC.le
  have hd := denom_pos (ht.trans htu) hu
  have hd' : 2*C*(1-zeta u) ≤ 2*C*(1-zeta t) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left hz _) (mul_nonneg (by decide +kernel) posC.le)
  exact (div_le_div_of_nonneg_left (add_nonneg (Nat.cast_nonneg _) zero_le_one) hd hd').trans
    (div_le_div_of_nonneg_right (add_le_add_left htu' _) hd.le)

theorem b_mono {t u : ℕ} (hx : 0 ≤ ξ) (htu : t ≤ u) :
    b t ξ ≤ b u ξ :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr htu) (by decide +kernel : 0 ≤ H)) _) hx) posC.le

/-- A setup payment is divided by the lower endpoint. Stream fees
are evaluated at the upper endpoint. -/
def cost (l u : ℕ) (pset α β ξ : ℚ) : ℚ :=
  K*(pset/l + max α (β + a u + b u ξ))

theorem window {l u : ℕ} {c : ℚ} (hl : 1 ≤ l) (hlt : l ≤ t)
    (htu : t ≤ u) (hu : u ≤ 2^128) (hs : 0 ≤ pset) (hx : 0 ≤ ξ)
    (h : loss ≤ pset + t * max α (β + a t + b t ξ))
    (hc : cost l u pset α β ξ < c) :
    loss < c*t/K := by
  have hp : 0 < (l:ℚ) := Nat.cast_pos.mpr hl
  have htp : 0 < (t:ℚ) := Nat.cast_pos.mpr (hl.trans hlt)
  have hm : β + a t + b t ξ ≤ β + a u + b u ξ :=
    add_le_add (add_le_add_right (a_mono (hl.trans hlt) hu htu) _) (b_mono hx htu)
  have h1 := add_le_add (div_le_div_of_nonneg_left hs hp (Nat.cast_le.mpr hlt))
    (max_le_max le_rfl hm : max α _ ≤ _)
  have h2 : K * (loss / t) < c := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_trans ?_ h1) posK.le) hc
    rw [div_le_iff₀ htp, add_mul, div_mul_cancel₀ _ htp.ne', mul_comm _ (t:ℚ)]
    exact h
  apply (lt_div_iff₀ posK).mpr
  rw [← mul_div_assoc, div_lt_iff₀ htp, mul_comm K] at h2
  exact h2

theorem finish (ht : 1 ≤ t) (htK : t ≤ 2^128) (hs : 0 ≤ pset) (hx : 0 ≤ ξ)
    (h : loss ≤ pset + t * max α (β + a t + b t ξ))
    (hc : cost 1 (2^128) pset α β ξ < 875020/1000000) :
    loss < (875020/1000000)*t/K :=
  window le_rfl ht htK le_rfl hs hx h hc

theorem split_bound (ht : 1 ≤ t) (htK : t ≤ 2^128) (hs : 0 ≤ pset) (hx : 0 ≤ ξ)
    (h : loss ≤ pset + t * max α (β + a t + b t ξ))
    (lo : cost 1 (2^127) pset α β ξ < 875000001/1000000000)
    (hi : cost (2^127+1) (2^128) pset α β ξ < 875000001/1000000000) :
    loss < (875000001/1000000000)*t/K := by
  by_cases hle : t ≤ 2^127
  · exact window le_rfl ht hle (by decide +kernel) hs hx h lo
  · exact window (by decide +kernel) (Nat.lt_of_not_ge hle) htK le_rfl hs hx h hi

end CST2.WorkBudget
#print axioms CST2.WorkBudget.posC
#print axioms CST2.WorkBudget.posVC
#print axioms CST2.WorkBudget.posK
#print axioms CST2.WorkBudget.zeta_bounds
#print axioms CST2.WorkBudget.denom_pos
#print axioms CST2.WorkBudget.b_nonneg
#print axioms CST2.WorkBudget.pairs
#print axioms CST2.WorkBudget.numerator
#print axioms CST2.WorkBudget.shared
#print axioms CST2.WorkBudget.path
#print axioms CST2.WorkBudget.composition
#print axioms CST2.WorkBudget.independent
#print axioms CST2.WorkBudget.a_mono
#print axioms CST2.WorkBudget.b_mono
#print axioms CST2.WorkBudget.window
#print axioms CST2.WorkBudget.finish
#print axioms CST2.WorkBudget.split_bound
