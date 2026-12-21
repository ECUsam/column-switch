import WorkBudget

/-! Appendix D.3. The permutation and the tree use the same remaining budget R.
An indexed lookup can additionally evaluate at most S private permutation entries.
The correction for S is additive and is paid once per path. -/
noncomputable section
namespace CST2.HybridBudget
open WorkBudget
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def reserve : ℕ := 122881
def starts : ℕ := 212990
def denominator : ℚ := 2*C*(1 - (K + reserve - 1)/(V*C))
def bulk : ℚ := (K+1)/denominator + (starts:ℚ)/C
def excess : ℚ := (2*(reserve:ℚ) + (reserve:ℚ)*(reserve+1))/denominator

theorem constants :
    0 < denominator ∧ denominator ≤ 2*C ∧ 0 ≤ bulk ∧
    K * bulk < 1/2 + 1/2^92 ∧ K * excess < 1/2^95 := by
  decide +kernel

theorem denom_lower {t S : ℕ} (ht : t ≤ 2^128) (hs : S ≤ reserve) :
    denominator ≤ 2*C*(1-zeta (t+S)) := by
  have h : ((t+S : ℕ) : ℚ) ≤ K + reserve := by
    unfold K
    exact_mod_cast Nat.add_le_add ht hs
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (div_le_div_of_nonneg_right (sub_le_sub_right h 1) posVC.le) _)
    (mul_nonneg (by decide +kernel) posC.le)

theorem private_terms {P S t : ℕ} (ht : 1 ≤ t) (hp : P ≤ t) (hs : S ≤ reserve) :
    ((P+S:ℕ):ℚ)*(((P+S:ℕ):ℚ)+1) ≤ (P:ℚ)*(P+1) +
      (t:ℚ) * (2*(reserve:ℚ)+(reserve:ℚ)*(reserve+1)) := by
  have ps : (P:ℚ) * S ≤ (t:ℚ) * reserve := by exact_mod_cast Nat.mul_le_mul hp hs
  have cs : (S:ℚ)*(S+1) ≤ (t:ℚ) * ((reserve:ℚ)*(reserve+1)) := by
    have q : S*(S+1) ≤ t*(reserve*(reserve+1)) := calc
      _ ≤ reserve*(reserve+1) := Nat.mul_le_mul hs (Nat.add_le_add_right hs 1)
      _ ≤ _ := Nat.le_mul_of_pos_left _ ht
    exact_mod_cast q
  rw [Nat.cast_add]
  linarith only [ps,cs]

/-- Charge M distinct non-work-final inputs. The fixed starts are additional
targets, not extra independent compression calls. -/
def rawTree (M N U : ℕ) : ℚ :=
  tree M N U + (M:ℚ) * ((starts:ℚ)/C)

theorem combined {M N U P R t S : ℕ}
    (h1 : 1 ≤ t) (ht : t ≤ 2^128) (hs : S ≤ reserve)
    (hn : N ≤ P) (hc : M + P + U ≤ R) (hr : R ≤ t) :
    rawTree M N U + sponge (t+S) (P+S) ≤ (R:ℚ)*bulk + (t:ℚ)*excess := by
  let v : ℚ := M.choose 2 + (M:ℚ)*((N:ℚ)+U)
  have hden := constants.1
  have hv : 0 ≤ v := add_nonneg (Nat.cast_nonneg _) (mul_nonneg
    (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  have htree : tree M N U ≤ 2*v/denominator := by
    have hd := div_le_div_of_nonneg_left (mul_nonneg (by decide +kernel : (0:ℚ) ≤ 2) hv)
      hden constants.2.1
    rw [mul_div_mul_left _ _ (by decide +kernel : (2:ℚ) ≠ 0)] at hd
    exact hd
  have hperm : sponge (t+S) (P+S) ≤
      ((P+S:ℕ):ℚ)*(((P+S:ℕ):ℚ)+1)/denominator :=
    div_le_div_of_nonneg_left
      (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _) zero_le_one))
      hden (denom_lower ht hs)
  have hnum := numerator (M:=M) (t:=t) (R:=R) (x:=R-M) (U:=U)
    (by omega) hn (by omega) hr
  have htk : (t:ℚ) ≤ K := by unfold K; exact_mod_cast ht
  have hmain : 2*v + (P:ℚ)*(P+1) ≤ (R:ℚ)*(K+1) :=
    hnum.trans (mul_le_mul_of_nonneg_left (add_le_add_left htk _) (Nat.cast_nonneg _))
  have hpriv := private_terms (P:=P) h1 (by omega) hs
  have bound : tree M N U + sponge (t+S) (P+S) ≤
      (R:ℚ)*((K+1)/denominator) + (t:ℚ)*excess := by
    refine (add_le_add htree hperm).trans ?_
    unfold excess
    rw [← add_div, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith only [hmain,hpriv]) hden.le
  have hrm : (M:ℚ) ≤ R := by exact_mod_cast (show M ≤ R by omega)
  have hf := mul_le_mul_of_nonneg_right hrm
    (div_nonneg (Nat.cast_nonneg starts) posC.le)
  unfold rawTree bulk
  linarith only [bound,hf]

end CST2.HybridBudget
