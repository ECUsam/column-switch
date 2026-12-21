import V17LoadStep
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Sum the one-message deletion inequalities up to J. Beyond J
the trivial bound on the number of collision rows makes the worst
normalized load nonincreasing. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.V17Load
open V16Lists
set_option maxHeartbeats 2300000

variable {M H : Type} (a : Sheet) (A : Fin a.n → M → H)

def mass (R : Finset M) : ℚ := ∑ i, (height A R i : ℚ)

theorem first_height (R : Finset M) (h : R.card = 1) : mass a A R ≤ a.n := by
  have hi : ∀ i, height A R i ≤ 1 := by
    intro i
    apply Finset.sup_le_iff.mpr
    exact fun _ _ => (card_filter_le ..).trans h.le
  have q : mass a A R ≤ ∑ _ : Fin a.n, (1:ℚ) := by
    apply sum_le_sum
    intro i _
    exact_mod_cast hi i
  simpa using q

theorem recurrence (k : ℕ) (b : ℚ) (R : Finset M) (h : R.card = k+2)
    (hb : ∀ S : Finset M, S.card = k+1 → mass a A S ≤ b) :
    ((k:ℚ)+1) * mass a A R + a.n ≤ ((k:ℚ)+2)*b + (rows A R).card := by
  have hsum := total A R (by omega)
  rw [Fintype.card_fin,h,show k + 2 - 1 = k + 1 by omega] at hsum
  have hh : ((k:ℚ)+1) * mass a A R + a.n ≤
      (∑ y ∈ R, mass a A (R.erase y)) + (rows A R).card := by
    unfold mass
    exact_mod_cast hsum
  refine le_trans hh (add_le_add_left ?_ _)
  have hmax := sum_le_sum (s:=R) (g:=fun _ => b)
    (fun y hy => hb (R.erase y) (by rw [card_erase_of_mem hy,h]; omega))
  rw [sum_const,nsmul_eq_mul,h,Nat.cast_add,Nat.cast_ofNat] at hmax
  exact hmax

variable (hc : ∀ R : Finset M, 2 ≤ R.card → R.card ≤ J a →
  (rows A R).card ≤ a.z * (R.card-1))

include hc

theorem short (k : ℕ) (hk : k+1 ≤ J a) (R : Finset M) (h : R.card = k+1) :
    mass a A R ≤ (a.n:ℚ) + ((k:ℚ)+1)*a.z*harmonic k := by
  induction k generalizing R with
  | zero =>
    have f := first_height a A R h
    simpa [harmonic] using f
  | succ k ih =>
    have c := hc R (by omega) (h.le.trans hk)
    rw [h,show k+1+1-1=k+1 by omega] at c
    have d : ((rows A R).card:ℚ) ≤ (a.z:ℚ)*((k:ℚ)+1) := by exact_mod_cast c
    have e := recurrence a A k _ R h (ih (by omega))
    have t := e.trans (add_le_add_right d _)
    rw [harmonic, Nat.cast_succ, show (k:ℚ)+1+1=k+2 by ring,mul_add,
      show ((k:ℚ)+2)*a.z * (1/(k+2)) = a.z by
        rw [mul_comm _ (a.z:ℚ),mul_assoc, mul_one_div,div_self (by positivity),mul_one]]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (k:ℚ)+1)
    linarith only [t]

theorem long (v : ℕ) (R : Finset M) (h : R.card = J a + v) :
    mass a A R ≤ (R.card:ℚ) * Bz a := by
  induction v generalizing R with
  | zero =>
    have j : 0 < J a := Nat.succ_pos _
    have h₀ : R.card = J a := h
    have h₁ := short a A hc (J a-1) (by omega) R (by omega)
    rw [h₀,Bz,mul_add,mul_div_cancel₀ _ (Nat.cast_pos.mpr j).ne']
    have he : ((J a-1:ℕ):ℚ) + 1 = (J a:ℚ) := by exact_mod_cast Nat.sub_add_cancel j
    rw [he,mul_assoc] at h₁
    exact h₁
  | succ v ih =>
    let k := J a + v - 1
    have j : 0 < J a := Nat.succ_pos _
    have he : J a + v = k+1 := by omega
    have hrec := recurrence a A k (((k:ℚ)+1) * Bz a) R (by omega) (by
      intro S hs
      have z := ih S (hs.trans he.symm)
      rw [hs,Nat.cast_succ] at z
      exact z)
    have all : ((rows A R).card:ℚ) ≤ a.n := by
      exact_mod_cast (card_le_univ (rows A R)).trans_eq (Fintype.card_fin _)
    rw [show R.card = k+2 by omega,Nat.cast_add,Nat.cast_ofNat]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (k:ℚ)+1)
    linarith only [hrec,all]

omit hc in
theorem projected (hm : J a ≤ a.p.m)
    (bound : ∀ R : Finset M, 2 ≤ R.card → R.card ≤ J a →
      (rows A R).card ≤ a.z * (R.card-1)) : V16Lists.projected a A := by
  intro R h
  have j : 0 < J a := Nat.succ_pos _
  have z := long a A bound (a.p.m-J a) R (by omega)
  have pos : 0 < R.card := by omega
  unfold V16Lists.load
  rw [← sum_div]
  exact (div_le_iff₀ (Nat.cast_pos.mpr pos : (0:ℚ) < R.card)).mpr (z.trans_eq (mul_comm _ _))

end CST2.V17Load
