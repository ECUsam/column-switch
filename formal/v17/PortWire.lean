import BatchWire

/-! At a scalar port the old claim and announced row values are
determined by the previous folded table. No correctness assumptions
on these values are needed to derive the batch identities. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.PortWire
open Tensor HonestRun HonestBatch ReverseBatch ReverseFold BatchLaw BatchWire SwitchPort
set_option maxHeartbeats 2800000
set_option maxRecDepth 6400

variable {E Y V U Z I : Type} [Field E] {n N s k : ℕ}
section Between
variable [AddCommGroup Y] [Module E Y] (j : Step E (Fin N) Y E)

def current : Y →ₗ[E] E :=
  (1-j.t) • j.a + j.t • j.b + (j.t*(1-j.t)) • (j.h + j.t • j.k)

def values (i : Fin N) := (1-j.t) • j.f i + j.t • j.g i

variable [AddCommGroup V] [Module E V] (flat : (V × V) ≃ₗ[E] Y)

def left (l : Y →ₗ[E] E) : V →ₗ[E] E :=
  (l.comp flat.toLinearMap).comp (LinearMap.inl E V V)

def right (l : Y →ₗ[E] E) : V →ₗ[E] E :=
  (l.comp flat.toLinearMap).comp (LinearMap.inr E V V)

theorem pair (l : Y →ₗ[E] E) (x : V × V) :
    l (flat x) = left flat l x.1 + right flat l x.2 := by
  change l (flat x) = l (flat (x.1,0)) + l (flat (0,x.2))
  rw [← map_add,← map_add]
  simp

variable [AddCommGroup U] [Module E U] [Fintype I]
theorem step (π : (Fin 27 ⊕ Unit ⊕ I) ≃ Fin s)
    (shift : Z → Fin 27 → E) (z : Z) (b : Batch E I N s) (f : Step E (Fin n) V U)
    (hl : f.a = bump (left flat (current j)) (left flat ∘ j.D) b.1 (weight π (shift z) b.2))
    (hr : f.b = bump (right flat (current j)) (right flat ∘ j.D) b.1 (weight π (shift z) b.2))
    (hc : f.q.eval 0 + f.q.eval 1 =
        nextClaim (j.q.eval j.t) (values j) b.1 (weight π (shift z) b.2)) :
    ∀ x, ReverseBatch.error (port j) π shift (flat x) z b =
      old f x - (f.q.eval 0 + f.q.eval 1) := by
  refine BatchWire.batch (port j) π shift flat.toEquiv z b f _ _ _ _ _ _ ?_ ?_ hl hr hc
  · intro x
    exact congrArg (fun v => v - j.q.eval j.t) (pair flat (current j) x)
  · intro x i
    exact congrArg (fun v => v - values j (b.1 i)) (pair flat (j.D (b.1 i)) x)

end Between

def unit (i : Word Bool k) : Vec E k := fun j => if i = j then 1 else 0

def dual (l : Vec E k →ₗ[E] E) : Vec E k := fun i => l (unit i)

theorem evaluate (l : Vec E k →ₗ[E] E) (x : Vec E k) : l x = dot (dual l) x := by
  have h : ∑ i, x i • (unit i : Vec E k) = x := by
    funext j
    simp [Pi.smul_apply,unit,mul_ite]
  have ha := congrArg l h.symm
  rw [map_sum] at ha
  refine ha.trans ?_
  apply sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,mul_comm]
  rfl

theorem last (j : Step E (Fin N) (Vec E k) E) (d : Fin s → Fin N)
    (x : Vec E k) (η : Fin s → E) :
    ReverseEnd.total (port j) x d η =
      dot (bumped (dual (current j)) (dual ∘ j.D) d η) x -
      nextClaim (j.q.eval j.t) (values j) d η := by
  apply BatchWire.wire
  · exact congrArg (fun v => v - j.q.eval j.t) (evaluate (current j) x)
  · intro i
    exact congrArg (fun v => v - values j (d i)) (evaluate (j.D (d i)) x)

end CST2.PortWire
#print axioms CST2.PortWire.pair
#print axioms CST2.PortWire.step
#print axioms CST2.PortWire.evaluate
#print axioms CST2.PortWire.last
