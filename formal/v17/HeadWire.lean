import PortWire
import FinishHead

/-! The initial scalar port. Each concrete coordinate query contributes
its linear scalar functional and its observed announcement. The fixed
query may be zero. No independence of the registered weights is used. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.HeadWire
open Tensor Coordinates CST2.Bind Head FinishHead ReverseFold BatchLaw BatchWire
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000

variable {F K N C I V U Z : Type} [Field F] [Field K] [Algebra F K]
  {a b n m s : ℕ}

def atRow (K : Type) [Field K] [Algebra F K] (v : Word Bool b → F) :
    Candidate F K b →ₗ[K] K where
  toFun x := x v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def form (F : Type) [Field F] [Algebra F K] (h : Word Bool b → K) :
    Candidate F K b →ₗ[K] K :=
  ∑ i, h i • atRow K (Pi.basisFun F (Word Bool b) i)

theorem scalar (h : Word Bool b → K) (v : Word Bool a → K) (x : Candidate F K b) :
    (query F h v).scalar x = form F h x := by
  simp [query,form,LinearMap.sum_apply,atRow]

theorem empty (p : (Word Bool a → K) →ₗ[K] K) (x : Candidate F K b) :
    (query F (0 : Word Bool b → K) (0 : Word Bool a → K)).pass p x = 0 := by
  simp [Lift.Query.pass,query]

variable [Fintype N] [Fintype C]
  (D : N → Word Bool b → F) (Y : N → Word Bool a → F) (addr : N ↪ Fin n)
  (h₀ : Word Bool b → K) (v₀ : Word Bool a → K)
  (h : C → Word Bool b → K) (v : C → Word Bool a → K) (w : Draw K C a)

def row (K : Type) [Field K] [Algebra F K] (j : Fin n) : Candidate F K b →ₗ[K] K :=
  if hi : ∃ i, addr i = j then atRow K (D hi.choose) else 0

def leaf (j : Fin n) : K :=
  if hi : ∃ i, addr i = j then observer F K (Word Bool a) w.1 (Y hi.choose) else 0

theorem residual (q₀ : Claim F K a b) (q : C → Claim F K a b)
    (x : Candidate F K b) (j : Fin n) :
    (state D Y q₀ q w addr).residual x j = row D addr K j x - leaf Y addr w j := by
  by_cases hi : ∃ i, addr i = j
  · obtain ⟨i,rfl⟩ := hi
    have ha : ∃ l, addr l = addr i := ⟨i,rfl⟩
    rw [FinishHead.residual,row,leaf,dite_eq_left ha,dite_eq_left ha,
      addr.injective ha.choose_spec]
    rfl
  · simp [state,row,leaf,hi]

def current (F : Type) [Field F] [Algebra F K] : Candidate F K b →ₗ[K] K :=
  form F h₀ + ∑ i, w.2 i • form F (h i)

def announced : K := obs w v₀ + ∑ i, w.2 i * obs w (v i)

theorem delta (x : Candidate F K b) :
    (state D Y (query F h₀ v₀) (fun i => query F (h i) (v i)) w addr).delta x =
      current h₀ h w F x - announced v₀ v w := by
  simp only [state,Lift.Query.pass,scalar,query_value,current,announced,
    LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    mul_sub,sum_sub_distrib]
  ring

variable [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U] [Fintype I]

/-- The batch argument of the first Path.step. The three inputs left to
the caller are the verifier's updated dual rows and endpoint check. -/
theorem batch (flat : (V × V) ≃ₗ[K] Candidate F K b)
    (π : (Fin 27 ⊕ Unit ⊕ I) ≃ Fin s) (shift : Z → Fin 27 → K)
    (z : Z) (d : Batch K I n s) (f : Step K (Fin m) V U)
    (hl : f.a = bump (PortWire.left flat (current h₀ h w F))
      (PortWire.left flat ∘ row D addr K) d.1 (weight π (shift z) d.2))
    (hr : f.b = bump (PortWire.right flat (current h₀ h w F))
      (PortWire.right flat ∘ row D addr K) d.1 (weight π (shift z) d.2))
    (hc : f.q.eval 0 + f.q.eval 1 =
      nextClaim (announced v₀ v w) (leaf Y addr w) d.1 (weight π (shift z) d.2)) :
    ∀ x, ReverseBatch.error
      (state D Y (query F h₀ v₀) (fun i => query F (h i) (v i)) w addr)
      π shift (flat x) z d = old f x - (f.q.eval 0 + f.q.eval 1) := by
  refine BatchWire.batch
    (state D Y (query F h₀ v₀) (fun i => query F (h i) (v i)) w addr)
    π shift flat.toEquiv z d f _ _ _ _ _ _ ?_ ?_ hl hr hc
  · intro x
    exact (delta D Y addr h₀ v₀ h v w _).trans
      (congrArg (fun t => t - announced v₀ v w) (PortWire.pair flat _ x))
  · intro x i
    exact (residual D Y addr w _ _ _ _).trans
      (congrArg (fun t => t - leaf Y addr w (d.1 i)) (PortWire.pair flat _ x))

end CST2.HeadWire
#print axioms CST2.HeadWire.scalar
#print axioms CST2.HeadWire.empty
#print axioms CST2.HeadWire.residual
#print axioms CST2.HeadWire.delta
#print axioms CST2.HeadWire.batch
