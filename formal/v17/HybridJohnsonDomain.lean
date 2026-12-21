import MotherRoot
import Mathlib.Algebra.CharP.Defs

/-!
Exact generator checks for the length-65,536 Hybrid domain. Both the
Johnson and the first-order head use the same two prime-field generators.
The computations use repeated squaring modulo p and apply inside any field
of the stated characteristic.
-/
noncomputable section
namespace CST2.HybridJohnson
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

def base (p : ℕ) := if p = 2013265921 then 31 else 3

def root (F : Type) [Field F] (p : ℕ) : F :=
  (base p : F) ^ ((p - 1) / 65536)

def squares (p x : ℕ) : ℕ → ℕ
  | 0 => x % p
  | n+1 => (squares p x n) ^ 2 % p

variable (F : Type) [Field F] (p : ℕ) [CharP F p]

theorem squares_cast (x n : ℕ) :
    (x : F) ^ (2^n : ℕ) = ((squares p x n : ℕ) : F) := by
  induction n with
  | zero => rw [pow_zero, pow_one, squares, ← CharP.cast_eq_mod F p x]
  | succ n ih =>
    rw [pow_succ, pow_mul, ih, squares, ← CharP.cast_eq_mod F p, Nat.cast_pow]

def oddPart (p : ℕ) := if p = 2013265921 then 15 else 127
def shift (p : ℕ) := if p = 2013265921 then 11 else 8
def residue (p : ℕ) := squares p (base p ^ oddPart p) (shift p)

omit [CharP F p] in
theorem residues (hp : p = 2013265921 ∨ p = 2130706433) :
    (p-1)/65536 = oddPart p * 2^shift p ∧
    squares p (residue p) 15 % p ≠ 1 % p ∧
    squares p (residue p) 16 = 1 := by
  rcases hp with rfl | rfl <;> decide +kernel

theorem primitive (hp : p = 2013265921 ∨ p = 2130706433) :
    IsPrimitiveRoot (root F p) 65536 := by
  obtain ⟨he, hh, h⟩ := residues p hp
  have hroot : root F p = (residue p : F) := by
    rw [root, he, pow_mul, ← Nat.cast_pow, squares_cast F p]
    rfl
  have hlo : ¬(root F p) ^ (2^15 : ℕ) = 1 := by
    rw [hroot, squares_cast F p]
    intro heq
    exact hh ((CharP.cast_eq_iff_mod_eq F p).mp (heq.trans Nat.cast_one.symm))
  have hhi : (root F p) ^ (2^(15+1) : ℕ) = 1 := by
    rw [hroot, squares_cast F p]
    change ((squares p (residue p) 16 : ℕ) : F) = 1
    rw [h, Nat.cast_one]
  exact IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime_pow hlo hhi)

/-- The full physical index set, before removal of unregistered rows. -/
theorem injective (hp : p = 2013265921 ∨ p = 2130706433) :
    Function.Injective (fun i : Fin 65536 => root F p ^ i.val) :=
  MotherRoot.powers _ (primitive F p hp)

end CST2.HybridJohnson
#print axioms CST2.HybridJohnson.squares_cast
#print axioms CST2.HybridJohnson.residues
#print axioms CST2.HybridJohnson.primitive
#print axioms CST2.HybridJohnson.injective
