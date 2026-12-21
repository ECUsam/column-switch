import ProtocolPath
import Mathlib.Data.Fintype.Sum

/-! Batch wiring in the reverse grammar. Rows are indexed by
occurrence. None of the input identities assumes that the old claim
is true or that any sampled residual vanishes. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.BatchWire
open Tensor HonestBatch HonestRun ReverseBatch ReverseFold BatchLaw
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000

variable {E I Y Z U V : Type} [Field E] {n N s k : ℕ}

def weight (π : (Fin 27 ⊕ Unit ⊕ I) ≃ Fin s) (z : Fin 27 → E) (p : E × (I → E))
    (i : Fin s) : E :=
  match π.symm i with
  | .inl j => z j + p.1 ^ (j.val+2)
  | .inr (.inl _) => p.1
  | .inr (.inr l) => p.2 l

def nextClaim (ν : E) (y : Fin N → E) (d : Fin s → Fin N) (η : Fin s → E) :=
  ν + ∑ i, η i * y (d i)

theorem split (a : State E Y N) (x : Y) (d : Fin s → Fin N) (η : Fin s → E)
    (oldValue ν : E) (row y : Fin N → E) (hd : a.delta x = oldValue - ν)
    (hr : ∀ i, a.residual x (d i) = row (d i) - y (d i)) :
    ReverseEnd.total a x d η =
      (oldValue + ∑ i, η i * row (d i)) - nextClaim ν y d η := by
  unfold ReverseEnd.total nextClaim
  rw [hd]
  have he : (∑ i, a.residual x (d i) * η i) =
      ∑ i, (η i * row (d i) - η i * y (d i)) := by
    apply sum_congr rfl
    intro i _
    rw [hr i]
    ring
  rw [he,sum_sub_distrib]
  ring

/-- Any draw permutation. In particular each of the shared powers,
the linear power and each independent coefficient occurs once. -/
theorem expand [Fintype I] (a : State E Y N) (π : (Fin 27 ⊕ Unit ⊕ I) ≃ Fin s)
    (shift : Z → Fin 27 → E) (x : Y) (z : Z) (b : Batch E I N s) :
    ReverseBatch.error a π shift x z b =
      ReverseEnd.total a x b.1 (weight π (shift z) b.2) := by
  unfold ReverseBatch.error Batch28.error ReverseEnd.total
  rw [← Equiv.sum_comp π (fun i => a.residual x (b.1 i) * weight π (shift z) b.2 i),
    Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [weight,add_assoc]

section Step
variable [AddCommGroup V] [Module E V] [AddCommGroup U] [Module E U]

def bump (w : V →ₗ[E] E) (D : Fin N → V →ₗ[E] E) (d : Fin s → Fin N)
    (η : Fin s → E) : V →ₗ[E] E := w + ∑ i, η i • D (d i)

theorem bump_apply (w : V →ₗ[E] E) (D : Fin N → V →ₗ[E] E) (d : Fin s → Fin N)
    (η : Fin s → E) (x : V) :
    bump w D d η x = w x + ∑ i, η i * D (d i) x := by
  simp [bump,LinearMap.sum_apply]

/-- The exact pointwise argument of Path.step. Only the dual rows and
their announced scalars enter the update, even if the support is partial. -/
theorem batch [Fintype I] (a : State E Y N) (π : (Fin 27 ⊕ Unit ⊕ I) ≃ Fin s)
    (shift : Z → Fin 27 → E) (flat : (V × V) ≃ Y) (z : Z) (b : Batch E I N s)
    (f : Step E (Fin n) V U) (l r : V →ₗ[E] E) (A B : Fin N → V →ₗ[E] E)
    (ν : E) (y : Fin N → E)
    (hd : ∀ x, a.delta (flat x) = l x.1 + r x.2 - ν)
    (hr : ∀ x i, a.residual (flat x) (b.1 i) = A (b.1 i) x.1 + B (b.1 i) x.2 - y (b.1 i))
    (hl : f.a = bump l A b.1 (weight π (shift z) b.2))
    (hr' : f.b = bump r B b.1 (weight π (shift z) b.2))
    (hc : f.q.eval 0 + f.q.eval 1 = nextClaim ν y b.1 (weight π (shift z) b.2)) :
    ∀ x, ReverseBatch.error a π shift (flat x) z b =
      old f x - (f.q.eval 0 + f.q.eval 1) := by
  intro x
  rw [expand, split _ _ _ _ _ ν (fun j => A j x.1 + B j x.2) y (hd x) (hr x),
    old,hl,hr',hc,bump_apply,bump_apply]
  simp only [mul_add,sum_add_distrib]
  ring

end Step

def bumped (w : Vec E k) (D : Fin N → Vec E k) (d : Fin s → Fin N)
    (η : Fin s → E) : Vec E k := fun j => w j + ∑ i, η i * D (d i) j

/-- The exact wire argument of Path.last, for arbitrary independent η. -/
theorem wire (a : State E (Vec E k) N) (x w : Vec E k) (D : Fin N → Vec E k)
    (d : Fin s → Fin N) (η : Fin s → E) (ν : E) (y : Fin N → E)
    (hd : a.delta x = dot w x - ν)
    (hr : ∀ i, a.residual x (d i) = dot (D (d i)) x - y (d i)) :
    ReverseEnd.total a x d η = dot (bumped w D d η) x - nextClaim ν y d η := by
  rw [split _ _ _ _ _ ν (fun j => dot (D j) x) y hd hr]
  have hu := HonestBatch.update D d η x w (dot w x) (fun i => dot (D (d i)) x)
    rfl (fun _ => rfl)
  exact congrArg (fun z => z - nextClaim ν y d η) hu.symm

end CST2.BatchWire
#print axioms CST2.BatchWire.split
#print axioms CST2.BatchWire.expand
#print axioms CST2.BatchWire.bump_apply
#print axioms CST2.BatchWire.batch
#print axioms CST2.BatchWire.wire
