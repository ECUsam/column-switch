import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum

/-! Certificates for the two prime characteristics. The squaring recursion
is proved in ZMod before any evaluation, so the checks reduce small
natural number expressions in the kernel. -/
namespace RationalSwitch.Prefix

private def squareStep (p a n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => (squareStep p (a*a % p) (n/2) k * (if n%2=0 then 1 else a)) % p

private theorem squareStep_cast (p a n k : ℕ) (hn : n < 2^k) :
    ((squareStep p a n k : ℕ) : ZMod p) = (a : ZMod p)^n := by
  induction k generalizing n a with
  | zero =>
    have h : n = 0 := by simpa using hn
    simp [squareStep,h]
  | succ k ih =>
    rw [pow_succ] at hn
    rw [squareStep, ZMod.natCast_mod, Nat.cast_mul, ih _ (n/2) (by omega),
      ZMod.natCast_mod, Nat.cast_mul, ← pow_two, ← pow_mul]
    split
    · rw [Nat.cast_one, mul_one, show 2*(n/2)=n by omega]
    · rw [← pow_succ, show 2*(n/2)+1=n by omega]

private theorem full (p a n : ℕ) (limit : n < 2^32) (h : squareStep p a n 32 = 1) :
    (a : ZMod p)^n = 1 := by
  rw [← squareStep_cast p a n 32 limit, h, Nat.cast_one]

private theorem proper (p a n : ℕ) (limit : n < 2^32)
    (h : squareStep p a n 32 % p ≠ 1 % p) : (a : ZMod p)^n ≠ 1 := by
  rw [← squareStep_cast p a n 32 limit, ← Nat.cast_one (R := ZMod p)]
  intro eq
  have he := congrArg ZMod.val eq
  rw [ZMod.val_natCast, ZMod.val_natCast] at he
  exact h he

theorem baby_prime : Nat.Prime 2013265921 := by
  refine lucas_primality _ ((31 : ℕ) : ZMod _) (full _ _ _ (by decide) (by decide +kernel)) ?_
  intro q hq h
  rw [show 2013265921-1 = 2^27*(3*5) by decide] at h
  have cases : q = 2 ∨ q = 3 ∨ q = 5 := by
    rcases hq.dvd_mul.mp h with h|h
    · exact .inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow h))
    · rcases hq.dvd_mul.mp h with h|h
      · exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h))
      · exact .inr (.inr ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h))
  rcases cases with rfl | rfl | rfl <;> exact proper _ _ _ (by decide) (by decide +kernel)

theorem koala_prime : Nat.Prime 2130706433 := by
  refine lucas_primality _ ((3 : ℕ) : ZMod _) (full _ _ _ (by decide) (by decide +kernel)) ?_
  intro q hq h
  rw [show 2130706433-1 = 2^24*127 by decide] at h
  have cases : q = 2 ∨ q = 127 := by
    rcases hq.dvd_mul.mp h with h|h
    · exact .inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow h))
    · exact .inr ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h)
  rcases cases with rfl | rfl <;> exact proper _ _ _ (by decide) (by decide +kernel)

end RationalSwitch.Prefix
