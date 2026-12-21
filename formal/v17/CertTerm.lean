import SharpFit
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Basic

/-! Integer certificates for a single admissible rank or the unsieved
last dimension. All inequalities keep the scaling factor 2^(129*(i+1)).
No rounding or external evaluation is used in these implications. -/
namespace CST2.CertTerm
set_option maxHeartbeats 1100000

abbrev term (Q n Z T L m a i j d D : ℕ) : Prop :=
  8192 * 2^(129*(i+1)) * j.factorial * (Q*L)^d * (L*n)^(j-d) *
    (n-Z)^((d-2)*(j-d)) * (m+1)^(j-a) ≤
      d.factorial * (j-d).factorial * (T-Z)^((d-2)*(j-d)) * Q^(j-a) * D

abbrev last (Q L m a i j D : ℕ) : Prop :=
  8 * 2^(129*(i+1)) * (Q*L)^j * (m+1)^(j-a) ≤ 13 * Q^(j-a) * D

theorem term_le {Q n Z T L m a i j d D : ℕ}
    (hq : 0 < Q) (hzt : Z < T) (ht : T ≤ n) (hd : d ≤ j) (hD : 0 < D)
    (h : term Q n Z T L m a i j d D) :
    (((j.choose d:ℚ) * ((Q:ℚ)*L)^d * ((L:ℚ)*n*Retain.rate n Z T^(d-2))^(j-d)) *
      SharpFit.cost Q m (j-a) / D) * ((2:ℚ)^(129*(i+1))) ≤ 1/8192 := by
  have hf : 0 < (d.factorial:ℚ) * (j-d).factorial :=
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have hc : (j.choose d : ℚ) =
      j.factorial / ((d.factorial:ℚ) * (j-d).factorial) := by
    apply (eq_div_iff hf.ne').mpr
    rw [← mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul_factorial_mul_factorial hd]
  have hp : 0 < ((d.factorial:ℚ) * (j-d).factorial *
      ((T-Z:ℕ):ℚ)^((d-2)*(j-d)) * (Q:ℚ)^(j-a) * D) :=
    mul_pos (mul_pos (mul_pos hf (pow_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hzt)) _))
      (pow_pos (Nat.cast_pos.mpr hq) _)) (Nat.cast_pos.mpr hD)
  unfold term at h
  have hn := (Nat.cast_le (α := ℚ)).mpr h
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hn
  rw [hc, Retain.rate, SharpFit.cost, ← Nat.cast_sub (hzt.le.trans ht), ← Nat.cast_sub hzt.le,
    mul_pow ((L:ℚ)*n), ← pow_mul, div_pow, div_mul_eq_mul_div (a := (j.factorial:ℚ)),
    mul_div_assoc' (((L:ℚ)*n)^(j-d)), div_mul_div_comm, div_mul_div_comm,
    div_div, div_mul_eq_mul_div, div_le_div_iff₀ hp (by decide +kernel), one_mul]
  convert hn using 1
  ring

theorem last_le {Q L m a i j D : ℕ} (hq : 0 < Q) (hD : 0 < D)
    (h : last Q L m a i j D) :
    (((Q:ℚ)*L)^j * SharpFit.cost Q m (j-a) / D) * ((2:ℚ)^(129*(i+1))) ≤ 13/8 := by
  have hp : 0 < (Q:ℚ)^(j-a) * D :=
    mul_pos (pow_pos (Nat.cast_pos.mpr hq) _) (Nat.cast_pos.mpr hD)
  unfold last at h
  have hn := (Nat.cast_le (α := ℚ)).mpr h
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hn
  rw [SharpFit.cost, mul_div_assoc', div_div, div_mul_eq_mul_div,
    div_le_div_iff₀ hp (by decide +kernel)]
  convert hn using 1 <;> ring

end CST2.CertTerm
#print axioms CST2.CertTerm.term_le
#print axioms CST2.CertTerm.last_le
