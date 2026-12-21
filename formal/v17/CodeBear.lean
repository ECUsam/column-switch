import CodeRS
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.CharP.Basic

/-! The evaluation domain of the two Fast instances. Verify the exact
half-order test in the prime subfield using bounded modular squares;
it passes unchanged to any field of that characteristic. -/
noncomputable section
namespace CST2.CodeBear
open CodeRS
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

def squares (p x : ℕ) : ℕ → ℕ
  | 0 => x % p
  | a+1 => (squares p x a)^2 % p

def omega (F : Type) [Field F] (p g : ℕ) : F := (g : F) ^ ((p-1)/2^18)

def points (F : Type) [Field F] (p g : ℕ) (i : Fin 262144) : F := omega F p g ^ i.val

variable (F : Type) [Field F]

theorem cast_squares (p : ℕ) [CharP F p] (x a : ℕ) :
    (squares p x a : F) = (x : F) ^ (2^a) := by
  induction a with
  | zero => rw [squares,← CharP.cast_eq_mod F p,pow_zero,pow_one]
  | succ a ih => rw [squares,← CharP.cast_eq_mod F p,Nat.cast_pow,ih,pow_succ (2:ℕ) a,pow_mul]

theorem half (p g u a : ℕ) [CharP F p]
    (decomp : ((p-1)/2^18) * 2^17 = u * 2^a)
    (check : squares p (g^u) a + 1 = p) :
    (omega F p g) ^ (2^17) = -1 := by
  rw [omega,← pow_mul,decomp,pow_mul,← Nat.cast_pow,← cast_squares F p,
    eq_neg_iff_add_eq_zero,← Nat.cast_add_one,check,CharP.cast_eq_zero F p]

theorem primitive (p g : ℕ) [CharP F p] (hp : ¬p ∣ 2)
    (h : (omega F p g) ^ (2^17) = -1) : IsPrimitiveRoot (omega F p g) (2^18) := by
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply orderOf_eq_of_pow_and_pow_div_prime
  · rw [show (2:ℕ)^18 = 2^17 * 2 by decide,pow_mul,h,neg_one_sq]
  · intro q hq hd
    have he := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hd)
    rw [he,show (2:ℕ)^18/2 = 2^17 by decide,h]
    intro heq
    apply hp
    rw [← CharP.cast_eq_zero_iff F p]
    simpa only [Nat.cast_ofNat,one_add_one_eq_two] using neg_eq_iff_add_eq_zero.mp heq

theorem distinct (p g : ℕ) (h : IsPrimitiveRoot (omega F p g) (2^18)) :
    Function.Injective (points F p g) := by
  intro i j he
  exact Fin.ext (h.pow_inj i.isLt j.isLt he)

theorem baby_root [CharP F 2013265921] : IsPrimitiveRoot (omega F 2013265921 31) (2^18) :=
  primitive F _ _ (by decide +kernel)
    (half F 2013265921 31 15 26 (by decide +kernel) (by decide +kernel))

theorem koala_root [CharP F 2130706433] : IsPrimitiveRoot (omega F 2130706433 3) (2^18) :=
  primitive F _ _ (by decide +kernel)
    (half F 2130706433 3 127 23 (by decide +kernel) (by decide +kernel))

variable [Fintype F]

theorem baby [CharP F 2013265921] :
    ListBound F (fun i => column 32768 (points F 2013265921 31 i)) 92714 (2530-1) :=
  fast _ (distinct F _ _ (baby_root F)) (Fintype.card_fin _)

theorem koala [CharP F 2130706433] :
    ListBound F (fun i => column 32768 (points F 2130706433 3 i)) 92714 (2530-1) :=
  fast _ (distinct F _ _ (koala_root F)) (Fintype.card_fin _)

end CST2.CodeBear
#print axioms CST2.CodeBear.cast_squares
#print axioms CST2.CodeBear.half
#print axioms CST2.CodeBear.primitive
#print axioms CST2.CodeBear.distinct
#print axioms CST2.CodeBear.baby_root
#print axioms CST2.CodeBear.koala_root
#print axioms CST2.CodeBear.baby
#print axioms CST2.CodeBear.koala
