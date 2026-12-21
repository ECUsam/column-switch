import PairMoment
import Mathlib.Algebra.Module.Prod

/-! Appendix C.1. An arbitrary finite source of lower matrices, with
repetitions, extended by a fresh independent slope vector. Conditioning
retains just the matrix, so executions with the same lower matrix are
in the same fiber. The new layer is linear and doubles the length. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.PairCondition
open PairSlope PairMoment Filtration
set_option maxHeartbeats 2200000
set_option maxRecDepth 6600

variable {F M J Ω : Type} [Field F] [AddCommGroup M] [Module F M]

def expand (C : M →ₗ[F] (J → F)) (s : J → F) : (M × M) →ₗ[F] (J × Bool → F) where
  toFun := layer C s
  map_add' := by
    intro x y
    funext z
    obtain ⟨j,b⟩ := z
    cases b <;> simp [layer,pair] <;> ring
  map_smul' := by
    intro c x
    funext z
    obtain ⟨j,b⟩ := z
    cases b <;> simp [layer,pair] <;> ring

theorem recover (C : M →ₗ[F] (J → F)) (s : J → F) (x : M × M) (j : J) :
    expand C s x (j,false) - expand C s x (j,true) = C x.2 j := by
  change (C x.1 j + (s j+1)*C x.2 j) - (C x.1 j + s j*C x.2 j) = C x.2 j
  ring

theorem preserves_injectivity (C : M →ₗ[F] (J → F)) (h : Function.Injective C)
    (s : J → F) : Function.Injective (expand C s) := by
  intro x y he
  have hy : C x.2 = C y.2 := by
    funext j
    rw [← recover C s x j,← recover C s y j,he]
  refine Prod.ext (h ?_) (h hy)
  funext j
  have he' := congrFun he (j,true)
  change C x.1 j + s j * C x.2 j = C y.1 j + s j * C y.2 j at he'
  rw [hy] at he'
  exact add_right_cancel he'

theorem length [Fintype J] {m i : ℕ} (h : Fintype.card J = m*2^i) :
    Fintype.card (J × Bool) = m*2^(i+1) := by
  rw [Fintype.card_prod,Fintype.card_bool,h,pow_succ,mul_assoc]

variable (C : Ω → M →ₗ[F] (J → F))

abbrev previous := Setoid.ker (fun x : Ω × (J → F) => C x.1)

def next (x : Ω × (J → F)) := expand (C x.1) x.2

variable [Fintype Ω] [Fintype F] [Fintype J]

theorem fiber_product (x : Ω × (J → F)) :
    fiber (previous C) x = (fiber (Setoid.ker C) x.1) ×ˢ (univ : Finset (J → F)) := by
  ext y
  rw [mem_product,mem_fiber,mem_fiber,and_iff_left (mem_univ _)]
  rfl

theorem conditional (f : (M →ₗ[F] (J → F)) → (J → F) → ℚ) (x : Ω × (J → F)) :
    avg (previous C) (fun y => f (C y.1) y.2) x =
      (∑ s : J → F, f (C x.1) s) / (Fintype.card (J → F):ℚ) := by
  let B := fiber (Setoid.ker C) x.1
  have h (u : Ω) (hu : u ∈ B) :
      (∑ s : J → F, f (C u) s) = ∑ s : J → F, f (C x.1) s := by
    have he : C x.1 = C u := mem_fiber.mp hu
    rw [he]
  rw [avg,fiber_product,sum_product,card_product,card_univ,Nat.cast_mul]
  rw [sum_congr rfl h,sum_const,nsmul_eq_mul]
  exact mul_div_mul_left _ _ (fiber_pos (Setoid.ker C) x.1).ne'

variable [Fintype M]

theorem propagation {w : ℚ} (hw : 1 ≤ w) (x : Ω × (J → F)) :
    avg (previous C) (fun y => total w (next C y)) x ≤
      factor F w ^ Fintype.card J *
      (((Fintype.card F:ℚ) + 1) / ((Fintype.card F:ℚ) - 1)) * total w (C x.1) ^ 2 := by
  exact (conditional C (fun c s => total w (expand c s)) x).trans_le (recurrence (C x.1) hw)

theorem codeprop {m i : ℕ} (h : Fintype.card J = m*2^i) {w : ℚ} (hw : 1 ≤ w)
    (x : Ω × (J → F)) :
    avg (previous C) (fun y => total w (next C y)) x ≤
      (1 + 2*(w-1)/(Fintype.card F:ℚ)) ^ (m*2^i) *
      (((Fintype.card F:ℚ) + 1) / ((Fintype.card F:ℚ) - 1)) * total w (C x.1) ^ 2 := by
  rw [← h]
  exact propagation C hw x

end CST2.PairCondition
#print axioms CST2.PairCondition.recover
#print axioms CST2.PairCondition.preserves_injectivity
#print axioms CST2.PairCondition.length
#print axioms CST2.PairCondition.fiber_product
#print axioms CST2.PairCondition.conditional
#print axioms CST2.PairCondition.propagation
#print axioms CST2.PairCondition.codeprop
