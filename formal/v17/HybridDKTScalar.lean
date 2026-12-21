import HybridDKTParameters
import CodeBear
import Mathlib.Data.Set.Card

/-! Scalar input, independent of projection or any commitment experiment.
The external statement is DKT Theorem 5.1 restricted to the upper branch
at rate 1/4 and characteristic p > max(k-1,B_partial). The conclusion uses
finite families, which suffice for the protocol. A caller with a different
proof of the scalar bound may bypass the external statement entirely. -/
open Polynomial
open scoped Classical
noncomputable section
namespace CST2.HybridDKT
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

def accepted {F : Type} [Field F] {n : ℕ} (domain : Fin n ↪ F)
    (y : Fin n → F) (k T : ℕ) (S : Finset F[X]) : Prop :=
  ∀ P ∈ S, P.degree < k ∧
    T ≤ ({i : Fin n | P.eval (domain i) = y i} : Set (Fin n)).ncard

def Scalar (F : Type) [Field F] (n k T L : ℕ) : Prop :=
  ∀ (domain : Fin n ↪ F) (y : Fin n → F) (S : Finset F[X]),
    accepted domain y k T S → S.card ≤ L

/-- Explicit external theorem parameter. The right side is DKT (40)
after multiplication by the positive denominator T - (k - 1). -/
def FirstOrder51 (F : Type) [Field F] : Prop :=
  ∀ (n k T m b j : ℕ), (11 - 1/4 : ℚ)^2 < 9*13 →
    inputs n k T m b j → max (k-1) b < ringChar F →
    ∀ (domain : Fin n ↪ F) (y : Fin n → F) (S : Finset F[X]),
      accepted domain y k T S →
      S.card * (T - (k-1)) ≤ numerator n k T b j

variable {F : Type} [Field F]

theorem finite_cap (h : FirstOrder51 F) {p : ℕ} [CharP F p]
    (hp : p = 2013265921 ∨ p = 2130706433) :
    Scalar F 65536 16384 30920 8999889007800 := by
  have hchar : max (16384-1) 3121 < ringChar F := by
    rw [ringChar.eq F p]
    rcases hp with rfl | rfl <;> decide +kernel
  intro domain y S hS
  have count := h 65536 16384 30920 6895 3121 13014
    upper_branch.1 upper_branch.2.2 hchar domain y S hS
  rw [exact_cap.1, exact_cap.2.1] at count
  omega

theorem scalar (h : FirstOrder51 F) {p : ℕ} [CharP F p]
    (hp : p = 2013265921 ∨ p = 2130706433) :
    Scalar F 65536 16384 30920 8999889007802 :=
  fun domain y S hS => (finite_cap h hp domain y S hS).trans (by decide +kernel)

/-- The same exponent as Rs::new with length 65536 and generator 31 or 3. -/
def root (F : Type) [Field F] (p : ℕ) : F :=
  ((if p = 2013265921 then 31 else 3 : ℕ) : F) ^ ((p-1)/65536)

theorem primitive (F : Type) [Field F] {p : ℕ} [CharP F p]
    (hp : p = 2013265921 ∨ p = 2130706433) :
    IsPrimitiveRoot (root F p) 65536 := by
  rcases hp with rfl | rfl
  · have he : root F 2013265921 = (CodeBear.omega F 2013265921 31)^4 := by
      rw [root, ite_eq_left rfl, CodeBear.omega, ← pow_mul]
      rfl
    rw [he]
    exact IsPrimitiveRoot.pow (by decide +kernel) (CodeBear.baby_root F)
      (by decide +kernel)
  · have he : root F 2130706433 = (CodeBear.omega F 2130706433 3)^4 := by
      rw [root, ite_eq_right (by decide +kernel), CodeBear.omega, ← pow_mul]
      rfl
    rw [he]
    exact IsPrimitiveRoot.pow (by decide +kernel) (CodeBear.koala_root F)
      (by decide +kernel)

def points (F : Type) [Field F] {p : ℕ} [CharP F p]
    (hp : p = 2013265921 ∨ p = 2130706433) : Fin 65536 ↪ F :=
  ⟨fun i => root F p ^ i.val, fun i j e =>
    Fin.ext ((primitive F hp).pow_inj i.isLt j.isLt e)⟩

end CST2.HybridDKT
#print axioms CST2.HybridDKT.finite_cap
#print axioms CST2.HybridDKT.scalar
#print axioms CST2.HybridDKT.primitive
