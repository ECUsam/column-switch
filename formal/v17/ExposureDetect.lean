import ExposureScheme

/-! Produce an actual finite order index for each failed exposure.
In scalar dimension one use the fixed slot regardless of its mask.
Otherwise index the selected mask in the full family. -/
open Finset Module
open scoped Classical
noncomputable section
namespace CST2.ExposureDetect
open Tensor ExposureHistory ExposureOrder ExposureScheme
set_option maxHeartbeats 3000000
set_option maxRecDepth 6800

theorem scalar {F S : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup S] [Module F S] {n m M Z : ℕ}
    (L : Word Bool n → S →ₗ[F] F) (x : Rows S m n) (odd : (2:F) ≠ 0)
    (dim : ∑ j, finrank F (LinearMap.range (L j)) = M)
    (bad : Z < ExposureScalar.zeros (encoded L x)) :
    ∃ j, target 1 n Z M ≤ cost (fun i => LinearMap.range (L i)) ExposureRule.scalar
      (encoded L x) (chooseMask n (if M=1 then 1 else 2^n) j) := by
  by_cases hm : M = 1
  · let j : Fin (if M=1 then 1 else 2^n) := ⟨0,by simp [hm]⟩
    refine ⟨j,?_⟩
    have h := ExposureOne.fixed (fun i => LinearMap.range (L i))
      (fun (a : Fin m) i => L i (x a i)) odd (dim.trans hm)
      (fun a i => ⟨x a i,rfl⟩) bad (chooseMask n (if M=1 then 1 else 2^n) j)
    rw [dim] at h
    exact h
  · obtain ⟨s,hs⟩ := ExposureScalar.scalar (fun i => LinearMap.range (L i)) (encoded L x) bad
    obtain ⟨j,hj⟩ := allMasks (n:=n) (r:=if M=1 then 1 else 2^n) (ite_eq_right hm) s
    refine ⟨j,?_⟩
    rw [hj,← dim]
    exact hs

theorem pair {F S : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup S] [Module F S] {n m M Z D : ℕ}
    (L : Word Bool n → S →ₗ[F] (F × F)) (x : Rows S m n)
    (dim : ∑ j, finrank F (LinearMap.range (L j)) = M)
    (hz : 2*Z ≤ D) (caps : ExposurePair.Limits (encoded L x) Z)
    (bad : D < ∑ a, TensorPlane.score (encoded L x a)) :
    ∃ j, target 2 n D M ≤ cost (fun i => LinearMap.range (L i)) ExposureRule.pair
      (encoded L x) (chooseMask n (2^n) j) := by
  obtain ⟨s,hs⟩ := ExposurePair.pair (fun i => LinearMap.range (L i)) (encoded L x) hz caps bad
  obtain ⟨j,hj⟩ := allMasks (n:=n) (r:=2^n) rfl s
  refine ⟨j,?_⟩
  rw [hj,← dim]
  exact hs

end CST2.ExposureDetect
#print axioms CST2.ExposureDetect.scalar
#print axioms CST2.ExposureDetect.pair
