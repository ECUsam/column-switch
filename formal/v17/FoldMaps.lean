import Mathlib.LinearAlgebra.Prod
import Mathlib.Algebra.Module.Basic

/-!
Appendix A.3. Express later direction coefficients in the coordinates
(y, r*y). The first lock loses surjectivity at endpoints, and the later
affine mix is onto for every parameter.
-/
namespace CST2.FoldMaps

variable {E : Type} [Field E]

def slope (E V : Type) [Field E] [AddCommGroup V] [Module E V] :
    (V × V) →ₗ[E] (V × V) :=
  (LinearMap.fst E V V).prod (LinearMap.snd E V V - LinearMap.fst E V V)

def lock (r : E) (V : Type) [AddCommGroup V] [Module E V] :
    (V × V) →ₗ[E] V :=
  (r*(1-r)) • (LinearMap.fst E V V + r • LinearMap.snd E V V)

def mix (r : E) (V : Type) [AddCommGroup V] [Module E V] :
    (V × V) →ₗ[E] V :=
  (1-r) • LinearMap.fst E V V + r • LinearMap.snd E V V

theorem slope_apply (E : Type) [Field E] {V : Type} [AddCommGroup V] [Module E V]
    (a b : V) : slope E V (a,b) = (a,b-a) := rfl

theorem lock_apply (r : E) {V : Type} [AddCommGroup V] [Module E V] (a b : V) :
    lock r V (a,b) = (r*(1-r)) • (a + r • b) := rfl

theorem mix_apply (r : E) {V : Type} [AddCommGroup V] [Module E V] (a b : V) :
    mix r V (a,b) = (1-r) • a + r • b := rfl

theorem slope_surjective (E V : Type) [Field E] [AddCommGroup V] [Module E V] :
    Function.Surjective (slope E V) := by
  rintro ⟨a,b⟩
  exact ⟨(a,b+a), by rw [slope_apply, add_sub_cancel_right]⟩

theorem lock_surjective {r : E} (V : Type) [AddCommGroup V] [Module E V]
    (h₀ : r ≠ 0) (h₁ : r ≠ 1) : Function.Surjective (lock r V) := by
  have h : r*(1-r) ≠ 0 := mul_ne_zero h₀ (sub_ne_zero.mpr h₁.symm)
  intro v
  refine ⟨((r*(1-r))⁻¹ • v, 0), ?_⟩
  rw [lock_apply, smul_zero, add_zero, smul_smul, mul_inv_cancel₀ h, one_smul]

theorem mix_surjective (r : E) (V : Type) [AddCommGroup V] [Module E V] :
    Function.Surjective (mix r V) := by
  intro v
  exact ⟨(v,v), by rw [mix_apply, ← add_smul, sub_add_cancel, one_smul]⟩

variable {X U V W : Type} [AddCommGroup X] [AddCommGroup U] [AddCommGroup V]
  [AddCommGroup W] [Module E X] [Module E U] [Module E V] [Module E W]

def second (r₁ : E) (e₁ : X ≃ₗ[E] U × U) (e₂ : U ≃ₗ[E] V × V) :
    X →ₗ[E] V × V :=
  (slope E V).comp (e₂.toLinearMap.comp ((lock r₁ U).comp e₁.toLinearMap))

def third (r₁ r₂ : E) (e₁ : X ≃ₗ[E] U × U) (e₂ : U ≃ₗ[E] V × V)
    (e₃ : V ≃ₗ[E] W × W) : X →ₗ[E] W × W :=
  (slope E W).comp (e₃.toLinearMap.comp ((mix r₂ V).comp
    (e₂.toLinearMap.comp ((lock r₁ U).comp e₁.toLinearMap))))

theorem second_surjective {r₁ : E} (e₁ : X ≃ₗ[E] U × U) (e₂ : U ≃ₗ[E] V × V)
    (h₀ : r₁ ≠ 0) (h₁ : r₁ ≠ 1) : Function.Surjective (second r₁ e₁ e₂) :=
  (slope_surjective E V).comp
    (e₂.surjective.comp ((lock_surjective U h₀ h₁).comp e₁.surjective))

theorem third_surjective {r₁ : E} (r₂ : E) (e₁ : X ≃ₗ[E] U × U)
    (e₂ : U ≃ₗ[E] V × V) (e₃ : V ≃ₗ[E] W × W)
    (h₀ : r₁ ≠ 0) (h₁ : r₁ ≠ 1) : Function.Surjective (third r₁ r₂ e₁ e₂ e₃) :=
  (slope_surjective E W).comp (e₃.surjective.comp
    ((mix_surjective r₂ V).comp
      (e₂.surjective.comp ((lock_surjective U h₀ h₁).comp e₁.surjective))))

end CST2.FoldMaps
#print axioms CST2.FoldMaps.slope_apply
#print axioms CST2.FoldMaps.lock_apply
#print axioms CST2.FoldMaps.mix_apply
#print axioms CST2.FoldMaps.slope_surjective
#print axioms CST2.FoldMaps.lock_surjective
#print axioms CST2.FoldMaps.mix_surjective
#print axioms CST2.FoldMaps.second_surjective
#print axioms CST2.FoldMaps.third_surjective
