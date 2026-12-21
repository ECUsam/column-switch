import HybridJohnsonDomain
import Mathlib.FieldTheory.Finite.Basic

/-! The two concrete quadratic bases. All computations involving the
production primes use iterated squaring modulo the characteristic. -/
noncomputable section
namespace CST2.DualPackDomain
set_option maxHeartbeats 2800000
set_option maxRecDepth 6000
open HybridJohnson

def nr (p : ℕ) := if p = 2013265921 then 11 else 3

variable {p : ℕ} (hp : p = 2013265921 ∨ p = 2130706433)

include hp in
theorem numerals :
    p ≠ 2 ∧ ¬ p ∣ nr p ∧ ¬ p ∣ 2 ∧
    (p-1)/2 = oddPart p * 2^(shift p + 15) ∧
    squares p (nr p ^ oddPart p) (shift p + 15) + 1 = p ∧
    p = 2*((p-1)/2) + 1 ∧
    p^2 / 2 = (p-1)/2 * (p+1) ∧ p+1 = 2*((p+1)/2) := by
  rcases hp with rfl | rfl <;> decide +kernel

variable (F : Type) [Field F] [CharP F p]

include hp in
theorem euler :
    (nr p : F) ^ ((p-1)/2) = -1 := by
  obtain ⟨_,_,_,e,s,_⟩ := numerals hp
  rw [e, pow_mul, ← Nat.cast_pow, squares_cast F p]
  apply eq_neg_iff_add_eq_zero.mpr
  rw [← Nat.cast_add_one, s, CharP.cast_eq_zero F p]

include hp in
theorem square_root [Fintype F] (hq : Fintype.card F = p^2) :
    ∃ z : F, z^2 = (nr p : F) := by
  obtain ⟨h2,hn,_,_,_,_,e,h⟩ := numerals hp
  have hr : ringChar F ≠ 2 := by rw [ringChar.eq F p]; exact h2
  have hz : (nr p : F) ≠ 0 := mt (CharP.cast_eq_zero_iff F p (nr p)).mp hn
  have hs : IsSquare (nr p : F) := by
    rw [FiniteField.isSquare_iff hr hz, hq, e, pow_mul, euler hp F, h, pow_mul,
      neg_sq, one_pow, one_pow]
  obtain ⟨z,hz'⟩ := hs
  exact ⟨z, (sq z).trans hz'.symm⟩

include hp in
theorem conjugate (z : F) (hz : z^2 = (nr p : F)) :
    z ^ p = -z ∧ z ≠ 0 ∧ -z ≠ z := by
  obtain ⟨_,hn,ht,_,_,e,_⟩ := numerals hp
  have hz0 : z ≠ 0 := by
    intro h
    exact hn ((CharP.cast_eq_zero_iff F p (nr p)).mp (by rw [← hz,h, sq,zero_mul]))
  have ht0 : (2:F) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using mt (CharP.cast_eq_zero_iff F p 2).mp ht
  refine ⟨?_,hz0,?_⟩
  · conv_lhs => rw [e, pow_succ, pow_mul, hz]
    rw [euler hp F,neg_one_mul]
  · intro he
    apply mul_ne_zero ht0 hz0
    rw [two_mul]
    exact (neg_eq_iff_add_eq_zero.mp he)

variable (K : Type) [Field K] [Algebra F K]

include F in
theorem characteristic : CharP K p := by
  constructor
  intro n
  rw [← CharP.cast_eq_zero_iff F p n]
  have inj := (algebraMap F K).injective
  rw [← inj.eq_iff, map_zero, map_natCast]

def phi [Fintype F] [Fintype K] : K ≃+* K :=
  letI : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  letI : CharP K p := characteristic (p:=p) F K
  frobeniusEquiv K p

variable [Fintype F] [Fintype K]

theorem power (x : K) : phi (p:=p) F K x = x^p := rfl

theorem twice (hq : Fintype.card F = p^2) (x : F) :
    phi (p:=p) F K (phi (p:=p) F K (algebraMap F K x)) = algebraMap F K x := by
  rw [power, power, ← map_pow, ← map_pow, ← pow_mul, ← sq, ← hq, FiniteField.pow_card]

theorem inverse (hk : Fintype.card K = p^6) (x : K) :
    (phi (p:=p) F K).symm x = x ^ (p^5) := by
  apply (phi (p:=p) F K).injective
  rw [RingEquiv.apply_symm_apply, power, ← pow_mul, ← pow_succ, ← hk, FiniteField.pow_card]

include hp in
theorem anti (z : F) (hz : z^2 = (nr p : F)) :
    phi (p:=p) F K (algebraMap F K z) = -(algebraMap F K z) ∧
      phi (p:=p) F K (algebraMap F K z) ≠ algebraMap F K z := by
  obtain ⟨hzp,_,hne⟩ := conjugate hp F z hz
  rw [power, ← map_pow, hzp]
  exact ⟨map_neg _ _, fun h => hne ((algebraMap F K).injective h)⟩

end CST2.DualPackDomain
