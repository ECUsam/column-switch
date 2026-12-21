import DirectionPivots
import DirectionWeights
import DirectionRows
import DirectionBox
import DirectionSlices

/-! Lemma A.2 by integer weights and interpolation on a finite set.
Pair the decreasing pivots with increasing seed offsets. Every variable
then has a pure power relation of degree at most m+1. The proof works
in arbitrary characteristic, including at singular solutions. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.Direction
open Eliminate DirectionSpan DirectionRows DirectionBox
set_option maxHeartbeats 900000

variable {E : Type} [Field E] {m k R : ℕ}

theorem single (S : Finset (Fin k → E)) (i : Fin k) (d : ℕ) :
    mon S (Pi.single i d) = powAt S i d := by
  funext x
  unfold mon powAt
  rw [prod_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj,pow_zero]
  · simp

/-- Over any field even a finite subset of the common zeros obeys the
pivot-specific product bound. No condition on the affine term B is used. -/
theorem product (A : (Fin m → E) →ₗ[E] (Fin k → E)) (hA : Function.Surjective A)
    (B : (Fin k → E) →ₗ[E] (Fin k → E)) (b : Fin k → E)
    (S : Finset (Fin k → E)) (hs : ∀ x : ↥S, A (H m x.val) + B x.val = b) :
    ∃ p : Fin k → Fin m, StrictAnti p ∧ S.card ≤ ∏ j, ((p j).val + j.val + 2) := by
  obtain ⟨p,u,hp,hn,hz⟩ := DirectionPivots.ordered_pivots A hA
  obtain ⟨w,hw,hmax⟩ := DirectionWeights.weights p hp
  let d (j : Fin k) := (p j).val + j.val + 2
  have hd (j : Fin k) : 0 < d j := by unfold d; omega
  refine ⟨p,hp, DirectionBox.bound S w d hd ?_⟩
  intro j
  rw [single]
  apply DirectionRows.reduce S A B b hs (p j) (u j) (hn j) (hz j) j w hw (hmax j)
  · apply Submodule.subset_span
    refine ⟨0, ?_, ?_⟩
    · simpa [wt] using Nat.mul_pos (hd j) (hw j)
    · funext x
      simp [mon]
  · intro i e he
    exact Submodule.subset_span ⟨Pi.single i e, (wt_single w i e).trans_lt he,
      (single S i e).symm⟩

theorem box (A : (Fin m → E) →ₗ[E] (Fin k → E)) (hA : Function.Surjective A)
    (B : (Fin k → E) →ₗ[E] (Fin k → E)) (b : Fin k → E)
    (S : Finset (Fin k → E)) (hs : ∀ x : ↥S, A (H m x.val) + B x.val = b) :
    S.card ≤ (m+1)^k := by
  obtain ⟨p,hp,h⟩ := product A hA B b S hs
  apply h.trans
  calc
    _ ≤ ∏ _ : Fin k, (m+1 : ℕ) :=
      prod_le_prod (fun j _ => DirectionPivots.degree hp j)
    _ = _ := by simp

variable [Fintype E]

theorem square (A : (Fin m → E) →ₗ[E] (Fin k → E)) (hA : Function.Surjective A)
    (B : (Fin k → E) →ₗ[E] (Fin k → E)) (b : Fin k → E) :
    (univ.filter fun z => A (H m z) + B z = b).card ≤ (m+1)^k :=
  box A hA B b _ fun x => (mem_filter.mp x.property).2

/-- Strengthened A.2 on the original tape of R independent seeds. -/
theorem sharp (hk : 1 ≤ k) (hR : k ≤ R)
    (A : (Fin m → E) →ₗ[E] (Fin k → E)) (hA : Function.Surjective A)
    (B : (Fin R → E) →ₗ[E] (Fin k → E)) (b : Fin k → E) :
    ((univ.filter fun z => A (H m z) + B z = b).card : ℚ) ≤
      ((m+1:ℕ):ℚ)^k / (Fintype.card E:ℚ)^k * Fintype.card (Fin R → E) :=
  DirectionSlices.sharp (fun _ _ => square) hk hR A hA B b

/-- The exact A.2 interface consumed by the original A.3 proof. -/
theorem lemmaA2 (E : Type) [Field E] [Fintype E] (m R : ℕ) :
    Eliminate.Direction E m R :=
  DirectionSlices.sharp_to_direction R (fun _ _ => square)

end CST2.Direction
#print axioms CST2.Direction.single
#print axioms CST2.Direction.product
#print axioms CST2.Direction.box
#print axioms CST2.Direction.square
#print axioms CST2.Direction.sharp
#print axioms CST2.Direction.lemmaA2
