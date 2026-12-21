import DualTurnContraction

/-! Binary coordinates, linear restrictions and the two deterministic
reblockings of a scalar tail. Each word is split high bit first. -/
open Finset Polynomial
open scoped Classical
noncomputable section
namespace CST2.V16Parse
open HonestRun ReverseFold ReverseThree ReverseBatch DualTurn
set_option maxHeartbeats 6000000
set_option maxRecDepth 22000
set_option genSizeOf false
set_option genInjectivity false

variable {E Y U : Type} [Field E] [AddCommGroup U] [Module E U] {N n i k m : ℕ}

def halves (E : Type) [Field E] (k : ℕ) :
    Vec E (k+1) ≃ₗ[E] (Vec E k × Vec E k) where
  toFun x := (fun w => x (false,w), fun w => x (true,w))
  invFun z w := if (show Bool × Tensor.Word Bool k from w).1
    then z.2 (show Bool × Tensor.Word Bool k from w).2
    else z.1 (show Bool × Tensor.Word Bool k from w).2
  left_inv x := by
    funext w
    change Bool × Tensor.Word Bool k at w
    obtain ⟨b,w⟩ := w
    cases b <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev Twins (E : Type) (k : ℕ) := Vec E k × Vec E k

def fstWeight (a : Twins E k →ₗ[E] E) : Vec E k →ₗ[E] E :=
  a.comp (LinearMap.inl E _ _)

def sndWeight (a : Twins E k →ₗ[E] E) : Vec E k →ₗ[E] E :=
  a.comp (LinearMap.inr E _ _)

theorem split_weight (a : Twins E k →ₗ[E] E) (x : Twins E k) :
    a x = fstWeight a x.1 + sndWeight a x.2 := by
  change a x = a (x.1,0) + a (0,x.2)
  rw [← map_add]
  simp

def up (D : Fin n → Vec E k →ₗ[E] U) (i : Fin n) :
    Vec E (k+1) →ₗ[E] (U × U) :=
  ((D i).prodMap (D i)).comp (halves E k).toLinearMap

def nextWeight {V B : Type} [AddCommGroup V] [Module E V]
    [AddCommGroup B] [Module E B] (s : Step E (Fin n) V B) : V →ₗ[E] E :=
  (1-s.t) • s.a + s.t • s.b + (s.t*(1-s.t)) • (s.h + s.t • s.k)

def down (s : Step E (Fin n) (Vec E (k+1)) (U × U))
    (D : Fin n → Vec E k →ₗ[E] U) (q : E[X]) (t : E) :
    Step E (Fin n) (Vec E k) U where
  D := D
  mask := s.mask
  f i := ((1-s.t) • s.f i + s.t • s.g i).1
  g i := ((1-s.t) • s.f i + s.t • s.g i).2
  a := fstWeight ((nextWeight s).comp (halves E k).symm.toLinearMap)
  b := sndWeight ((nextWeight s).comp (halves E k).symm.toLinearMap)
  h := 0
  k := 0
  q := q
  t := t

def connect (s : Step E (Fin n) (Vec E (k+1)) (U × U))
    (D : Fin n → Vec E k →ₗ[E] U) (q : E[X]) (t : E)
    (hd : s.D = up D) : Link s (down s D q t) where
  join := (halves E k).symm
  pack := LinearEquiv.refl E _
  mask := rfl
  code i x := by
    rw [hd]
    change ((D i).prodMap (D i)) (halves E k ((halves E k).symm x)) = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  leaf _ := rfl
  weight x := split_weight ((nextWeight s).comp (halves E k).symm.toLinearMap) x

end CST2.V16Parse

