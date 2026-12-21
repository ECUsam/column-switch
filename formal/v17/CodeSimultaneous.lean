import CodeRank
import CodeBridge

/-! Appendix C and E.3. Bundle all three deterministic consequences
of a good scalar setup, for every partial center and every selected
set of rows. The numerical checks only discharge field-size conditions.
The scalar setup event and its probability are separate inputs. -/
open Module Finset
open scoped Classical
noncomputable section
namespace CST2.CodeSimultaneous
open CodeProject CodeRank

variable {F I J : Type} [Field F] [Fintype I] [Fintype J]

def bounds (D : I → J → F) (U : Type) [AddCommGroup U] [Module F U] [Fintype U]
    (Z T L : ℕ) : Prop :=
  (∀ x : J → U, x ≠ 0 → (zeros D x).card ≤ Z) ∧
  (∀ (present : I → Prop) (y : I → U), (candidates D present y T).card < L) ∧
  (∀ S : Finset I, Z < S.card →
    ∃ g : (S → U) →ₗ[F] (J → U), g.comp (rows D U S) = LinearMap.id)

variable [Fintype F] {D : I → J → F} {Z T L : ℕ}

theorem vector (U : Type) [AddCommGroup U] [Module F U] [Fintype U]
    [FiniteDimensional F U] (hz : scalarZeros D Z) (hl : scalarList D T L)
    (hq : L.choose 2 < Fintype.card F) : bounds D U Z T L :=
  ⟨vector_zeros hz,list_strict hl hq,vector_rank hz⟩

/-- The number of interleaves can be any finite cardinal, even after
linear combinations reduce the width of an intermediate table. -/
theorem extension (K C : Type) [Field K] [Algebra F K] [Fintype K] [Fintype C]
    (hz : scalarZeros D Z) (hl : scalarList D T L)
    (hq : L.choose 2 < Fintype.card F) : bounds D (C → K) Z T L := by
  exact vector _ hz hl hq

theorem from_functionals (K C : Type) [Field K] [Algebra F K] [Fintype K] [Fintype C]
    (hz : scalarZeros D Z) (hl : ListBound F D T (L-1)) (hL : 0 < L)
    (hq : L.choose 2 < Fintype.card F) : bounds D (C → K) Z T L := by
  apply extension K C hz _ hq
  have hc := CodeBridge.strict_iff.mpr hl
  rwa [Nat.sub_add_cancel hL] at hc

def fits (L q : ℕ) : Prop := L < q ∧ L.choose 2 < q

theorem goldilocks {q : ℕ} (h : q = 2^64 - 2^32 + 1) :
    fits 220000 q ∧ fits 2426 q ∧ fits 36458 q ∧ fits 276944 q := by
  subst q
  simp only [fits,Nat.choose_two_right]
  decide +kernel

theorem bears {q : ℕ} (h : q = 2013265921^2 ∨ q = 2130706433^2) :
    fits 2530 q ∧ fits 2455 q := by
  rcases h with rfl|rfl <;> simp only [fits,Nat.choose_two_right] <;> decide +kernel

end CST2.CodeSimultaneous
#print axioms CST2.CodeSimultaneous.vector
#print axioms CST2.CodeSimultaneous.extension
#print axioms CST2.CodeSimultaneous.from_functionals
#print axioms CST2.CodeSimultaneous.goldilocks
#print axioms CST2.CodeSimultaneous.bears
