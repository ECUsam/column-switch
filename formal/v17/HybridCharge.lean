import HybridBudget
import HybridLocal
import HybridRawWire

/-! Shared work accounting for Theorem 5.2. The work count is read from
the actual ordered list of distinct and repeated compression queries. The
inequality D ≤ M is a consequence of the parser, including at a stopped prefix.
No independence is required between the three random counts. -/
noncomputable section
namespace CST2.HybridCharge
open WorkBudget HybridBudget HybridLocal
set_option maxHeartbeats 3000000
set_option maxRecDepth 7000

def B : ℚ := 343750247/1000000000
def small : ℚ := 1/10^12
def rate : ℚ := B + K*bulk + small
def limit : ℚ := 843751/1000000
def setupCost : ℚ := 14/2^160 + 1/2^169
def unit : ℚ := rate/K + excess

theorem valid :
    0 ≤ B ∧ 0 ≤ small ∧ 1-B ≤ rate ∧ 0 ≤ setupCost ∧
    setupCost + unit < limit/K := by decide +kernel

theorem guess {p t : ℕ} {r : Profile} (hp : p = 2013265921 ∨ p = 2130706433)
    (ht : t ≤ 2^128) : K*b t (xi p r) ≤ small := by
  have h := (bounds p r hp).2.2
  refine (mul_le_mul_of_nonneg_left (b_mono h.1 ht) posK.le).trans ?_
  unfold b
  rw [show ((2^128:ℕ) : ℚ) = K by decide +kernel, ← mul_div_assoc, ← mul_assoc]
  exact h.2.2.2.le

/-- Scaled charges are capped before we substitute the count of keys.
Replacing that count in a negative coefficient would be invalid. -/
theorem joint {p t D N R : ℕ} (r : Profile)
    (hp : p = 2013265921 ∨ p = 2130706433) (ht : t ≤ 2^128)
    (hn : N + D ≤ R) (hR : D + R = t) :
    R*bulk + (alpha p r*D + (beta p r + b t (xi p r))*N) ≤ (t:ℚ)*(rate/K) := by
  obtain ⟨_,_,_,ha,hb,_⟩ := bounds p r hp
  have hx := guess (r:=r) hp ht
  have hu : 0 ≤ B := valid.1
  have hsm := valid.2.1
  have hD : 0 ≤ (D:ℚ) := Nat.cast_nonneg _
  have hN : 0 ≤ (N:ℚ) := Nat.cast_nonneg _
  have hND : (N:ℚ) + D ≤ R := by exact_mod_cast hn
  have hNR : (N:ℚ) ≤ R := by linarith only [hND,hD]
  have hd' : (D:ℚ) + R = t := by exact_mod_cast hR
  have hβ : K*beta p r ≤ B := hb.le
  rw [← mul_div_assoc, le_div_iff₀ posK, ← hd']
  have hc : rate = B + K*bulk + small := rfl
  linarith only [mul_le_mul_of_nonneg_right ha hD, mul_le_mul_of_nonneg_right hβ hN,
    mul_le_mul_of_nonneg_right hx hN, mul_le_mul_of_nonneg_left hND hu,
    mul_le_mul_of_nonneg_left hNR hsm,
    mul_le_mul_of_nonneg_right valid.2.2.1 hD, congrArg (fun z : ℚ => z*R) hc]

def gate (p : ℕ) (r : Profile) (t D N : ℕ) : ℚ :=
  alpha p r*D + (beta p r + b t (xi p r))*N

theorem path {p t D M N P U S : ℕ} (r : Profile)
    (hp : p = 2013265921 ∨ p = 2130706433)
    (h1 : 1 ≤ t) (ht : t ≤ 2^128) (hs : S ≤ reserve)
    (hn : N ≤ P) (hc : M + D + P + U ≤ t) (hDM : D ≤ M) :
    rawTree M N U + sponge (t+S) (P+S) + gate p r t D N ≤ (t:ℚ)*unit := by
  let R := t-D
  have htree := combined (R:=R) (U:=U) (M:=M) h1 ht hs hn
    (by unfold R; omega) (by unfold R; omega)
  have hpr := joint (D:=D) (R:=R) (N:=N) r hp ht
    (by unfold R; omega) (by unfold R; omega)
  unfold unit gate
  linarith only [htree,hpr]

open HybridRawWire

theorem log_path {p t N P U S : ℕ} (r : Profile)
    (iv : Digest) (compress : Raw → Digest) (log : List Raw)
    (hp : p = 2013265921 ∨ p = 2130706433)
    (h1 : 1 ≤ t) (ht : t ≤ 2^128) (hs : S ≤ reserve) (hn : N ≤ P)
    (hc : HybridRaw.M (layout iv) compress log + HybridRaw.D (layout iv) compress log
      + P + U ≤ t) :
    rawTree (HybridRaw.M (layout iv) compress log) N U + sponge (t+S) (P+S) +
      gate p r t (HybridRaw.D (layout iv) compress log) N ≤ (t:ℚ)*unit :=
  path r hp h1 ht hs hn hc (raw_count iv compress log)

theorem finish {t : ℕ} (h1 : 1 ≤ t) :
    setupCost + (t:ℚ)*unit < limit*t/K := by
  have h : (1:ℚ) ≤ t := by exact_mod_cast h1
  have hp : (0:ℚ) < t := Nat.cast_pos.mpr h1
  have hsum := mul_lt_mul_of_pos_left valid.2.2.2.2 hp
  rw [mul_comm limit, mul_div_assoc]
  linarith only [hsum, mul_le_mul_of_nonneg_left h valid.2.2.2.1]

end CST2.HybridCharge
