import V17TiltBase

/-! Ordered independent pairs and triples. -/
open Finset Real
open scoped Classical
noncomputable section
namespace CST2.V17Tilt
open V17Core
set_option maxHeartbeats 2600000
set_option maxRecDepth 9000
variable {X : Type} [Fintype X]

theorem two (v : Prior X) (u : X → ℝ) (W : X → X → ℝ) (hu : ∀ x, 0 ≤ u x)
    (hs : ∑ x, u x = 1) (hn : ∀ x y, 0 ≤ W x y)
    (hp : ∀ x y, 0 < u x → 0 < u y → 0 < W x y) :
    0 < (∑ x, v.val x * ∑ y, v.val y * W x y) ∧
    (∑ x, u x * ∑ y, u y * Real.log (W x y)) ≤ 2 * divg u v.val +
      Real.log (∑ x, v.val x * ∑ y, v.val y * W x y) := by
  have g := gibbs (pair u u) (pair v.val v.val) (fun z => W z.1 z.2)
    (fun _ => mul_nonneg (hu _) (hu _)) (total hs hs)
    (fun _ => mul_pos (v.pos _) (v.pos _)) (fun _ => hn _ _) (by
      intro z h
      exact hp _ _ (pos_of_mul_pos_left h (hu z.2)) (pos_of_mul_pos_right h (hu z.1)))
  rw [unfold_pair,unfold_pair,tensor hs hs v.pos v.pos,← two_mul] at g
  exact g

theorem three (v : Prior X) (u : X → ℝ) (W : X → X → X → ℝ) (hu : ∀ x, 0 ≤ u x)
    (hs : ∑ x, u x = 1) (hn : ∀ x y z, 0 ≤ W x y z)
    (hp : ∀ x y z, 0 < u x → 0 < u y → 0 < u z → 0 < W x y z) :
    0 < (∑ x, v.val x * ∑ y, v.val y * ∑ z, v.val z * W x y z) ∧
    (∑ x, u x * ∑ y, u y * ∑ z, u z * Real.log (W x y z)) ≤ 3 * divg u v.val +
      Real.log (∑ x, v.val x * ∑ y, v.val y * ∑ z, v.val z * W x y z) := by
  have nn : ∀ t, 0 ≤ pair u u t := fun _ => mul_nonneg (hu _) (hu _)
  have vp : ∀ t, 0 < pair v.val v.val t := fun _ => mul_pos (v.pos _) (v.pos _)
  have g := gibbs (pair u (pair u u)) (pair v.val (pair v.val v.val))
    (fun z => W z.1 z.2.1 z.2.2)
    (fun _ => mul_nonneg (hu _) (nn _)) (total hs (total hs hs))
    (fun _ => mul_pos (v.pos _) (vp _)) (fun _ => hn _ _ _) (by
      intro z h
      have h' := pos_of_mul_pos_right h (hu z.1)
      exact hp _ _ _ (pos_of_mul_pos_left h (nn z.2))
        (pos_of_mul_pos_left h' (hu z.2.2)) (pos_of_mul_pos_right h' (hu z.2.1)))
  rw [tensor hs (total hs hs) v.pos vp,tensor hs hs v.pos v.pos,
    show divg u v.val + (divg u v.val + divg u v.val) = 3 * divg u v.val by ring] at g
  simp only [unfold_pair] at g
  exact g

end CST2.V17Tilt
