import DualHead
import HybridHistory

/-! Separated charges for the two head keys. The projection charge applies
to any declaration made after fixing a valid pair and before sampling the
projection, including choices that depend on other messages. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.DualHeadCount
open DualHead Tensor MotherAnchor MotherTable Coordinates CST2.Bind
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000

def scale : ℕ := 10^18 * 2^128
def budgetA : ℕ := 4
def budgetP : ℕ := 7280248018798
def fee (b : ℕ) : ℚ := (b : ℚ) / scale

def fits (q Q : ℕ) : Prop :=
  let n := 65536
  let c := q-(n-30920)
  let m := 2^40
  let L := 162578044189
  let J := q*L/c
  let u := c^3*(Q^2*m*(m-1)*(m-n))
  let t := (5+14)^2*J.choose 2*m*(m-1)*(m-n)*c^3 + 14^2*(q^2*L)^3
  let v := c*q^4*Q*Q
  let r := (2*J+m)*c*q^4*Q + L*q*Q^2 + 2*L*q^6
  0 < u ∧ scale*t ≤ budgetA*u ∧ 0 < v ∧ scale*r ≤ budgetP*v

theorem arithmetic {p : ℕ} (hp : p = 2013265921 ∨ p = 2130706433) :
    fits (p^2) ((p^2)^3) := by
  rcases hp with rfl | rfl <;> simp only [fits,Nat.choose_two_right] <;> decide +kernel

theorem margin :
    fee budgetA + fee budgetP < 7281 / (10^9 * 2^128) ∧
    0 ≤ fee budgetA ∧ 0 ≤ fee budgetP := by decide +kernel

theorem same_card {A : Type} (u v : Fintype A) :
    @Fintype.card A u = @Fintype.card A v := by rw [Subsingleton.elim u v]

theorem charge {d u b c v : ℕ} (hc : 0 < c) (hd : 0 < d)
    (hu : scale * u ≤ v * d) (h : d * b ≤ u * c) :
    (b : ℚ) / c ≤ fee v := by
  have hh : b * scale ≤ v * c := by
    refine le_of_mul_le_mul_left ?_ hd
    calc
      d * (b * scale) = scale * (d * b) := by ac_rfl
      _ ≤ scale * (u * c) := Nat.mul_le_mul_left _ h
      _ = scale * u * c := by ac_rfl
      _ ≤ v * d * c := Nat.mul_le_mul_right _ hu
      _ = d * (v * c) := by ac_rfl
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr hc)
    (Nat.cast_pos.mpr (show 0 < scale by decide +kernel))).mpr
  exact_mod_cast hh

variable {F K N : Type} [Field F] [Field K] [Algebra F K]
  [Fintype F] [Fintype K] [Fintype N] {p : ℕ}
  {D : N → Word Bool 14 → F} (hp : p = 2013265921 ∨ p = 2130706433)
  (hf : Fintype.card F = p^2) (hk : Fintype.card K = Fintype.card F ^ 3)
  (hN : Fintype.card N ≤ 65536)
  (hL : ListBound F D 30920 162578044189) (Y : N → Word Bool 5 → F)

def anchors (K : Type) [Field K] [Fintype K] [Algebra F K]
    (D : N → Word Bool 14 → F) (Y : N → Word Bool 5 → F) :=
  univ.filter fun z => ¬ Valid K D Y 30920 (2^40) z

def projected (D : N → Word Bool 14 → F) (Y : N → Word Bool 5 → F)
    (z : Pair K 5 14) (q₀ : Claim F K 5 14) (q : Fin 4 → Claim F K 5 14) :=
  if Valid K D Y 30920 (2^40) z then sampleFailures D Y 30920 q₀ q else ∅

include hp hf hk hN hL

theorem anchor_bound :
    ((anchors K D Y).card : ℚ) / Fintype.card (Pair K 5 14) ≤ fee budgetA := by
  have hq : 162578044189 < Fintype.card F := by
    rw [hf]
    rcases hp with rfl | rfl <;> decide +kernel
  have hn : 65536 - 30920 < Fintype.card F := by omega
  have h := two_anchors (m:=2^40) K hL hq hN hn (by decide +kernel) Y
  have hfit : fits (Fintype.card F) (Fintype.card K) := by
    rw [hk,hf]
    exact arithmetic hp
  have hc : 0 < Fintype.card (Pair K 5 14) := by
    simp only [Pair,Draw,Fintype.card_prod,word_card]
    have g := Nat.mul_pos (pow_pos (Fintype.card_pos (α:=K)) 5)
      (pow_pos (Fintype.card_pos (α:=K)) 14)
    exact Nat.mul_pos g g
  apply charge hc hfit.1 hfit.2.1
  rw [Nat.mul_assoc (_^3)]
  exact h

theorem project_bound (z : Pair K 5 14)
    (q₀ : Claim F K 5 14) (q : Fin 4 → Claim F K 5 14)
    (v v' : Word Bool 5 → K)
    (hi : q 2 = query F (chi 14 z.1.2) v)
    (hj : q 3 = query F (chi 14 z.2.2) v') :
    ((projected D Y z q₀ q).card : ℚ) / Fintype.card (Head.Draw K (Fin 4) 5)
      ≤ fee budgetP := by
  unfold projected
  split
  next hz =>
    have hq : 162578044189 < Fintype.card F := by
      rw [hf]
      rcases hp with rfl | rfl <;> decide +kernel
    have hn : 65536 - 30920 < Fintype.card F := by omega
    have h := MotherProjection.projection hL hq hN hn hk hz q₀ q 2 3 hi hj
    have hfit : fits (Fintype.card F) (Fintype.card K) := by
      rw [hk,hf]
      exact arithmetic hp
    have hc : 0 < Fintype.card (Head.Draw K (Fin 4) 5) := Fintype.card_pos
    apply charge hc hfit.2.2.1 hfit.2.2.2
    rw [Nat.mul_assoc (_ * _ * _)]
    refine h.trans (Nat.mul_le_mul_left _ (le_of_eq ?_))
    exact same_card _ _
  next =>
    rw [card_empty,Nat.cast_zero,zero_div]
    exact margin.2.2

end CST2.DualHeadCount
