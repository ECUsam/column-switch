import CodeBounds
import Projection
import Mathlib.Algebra.Polynomial.Roots

/-! Scalar Reed--Solomon distance and list bound for the actual
Vandermonde columns. The evaluation domain need only be injective. -/
open Finset Polynomial
open scoped Classical
noncomputable section
namespace CST2.CodeRS
set_option maxHeartbeats 1800000

variable {F ι V : Type} [Field F] {k n Z T L : ℕ}

/-- Bound agreements on any subset of the domain by the roots of a
nonzero difference polynomial. In particular, omissions are allowed. -/
theorem root_cap (α : ι → F) (ha : Function.Injective α) (u : Finset ι)
    {f g : F[X]} (hne : f ≠ g) (hf : f.natDegree ≤ Z) (hg : g.natDegree ≤ Z)
    (same : ∀ i ∈ u, f.eval (α i) = g.eval (α i)) : u.card ≤ Z := by
  classical
  have h : u.image α ⊆ (f-g).roots.toFinset := by
    intro a hmem
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hmem
    rw [Multiset.mem_toFinset,mem_roots (sub_ne_zero.mpr hne),IsRoot.def,eval_sub,same i hi,sub_self]
  rw [← card_image_of_injective u ha]
  exact (card_le_card h).trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans ((natDegree_sub_le _ _).trans (max_le hf hg))))

section General
variable [Fintype ι] [DecidableEq ι]

theorem rs (s : Finset V) (hit : V → Finset ι) (hn : Fintype.card ι = n)
    (hh : ∀ v ∈ s, T ≤ (hit v).card) (α : ι → F) (ha : Function.Injective α)
    (P : V → F[X]) (hp : Set.InjOn P ↑s) (hd : ∀ v ∈ s, (P v).natDegree ≤ Z)
    (y : ι → F) (agree : ∀ v ∈ s, ∀ i ∈ hit v, (P v).eval (α i) = y i)
    (ht : Z < T) (cut : n*(T-Z) < L*(T^2-n*Z)) : s.card < L := by
  refine CodeJohnson.johnson s hit hn hh ?_ ht cut
  intro v hv w hw hne
  refine root_cap α ha _ (fun he => hne (hp hv hw he)) (hd v hv) (hd w hw) ?_
  intro i hi
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hi
  exact (agree v hv i h₁).trans (agree w hw i h₂).symm
end General

def column (k : ℕ) (a : F) : Fin k → F := fun i => a ^ i.val

def poly (x : (Fin k → F) →ₗ[F] F) : F[X] :=
  ∑ i : Fin k, C (x (Pi.basisFun F (Fin k) i)) * X ^ i.val

theorem degree (x : (Fin k → F) →ₗ[F] F) : (poly x).natDegree ≤ k-1 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_X_pow_le ..).trans (by omega)

theorem recover (x : (Fin k → F) →ₗ[F] F) (i : Fin k) :
    (poly x).coeff i.val = x (Pi.basisFun F (Fin k) i) := by
  let c : F[X] →+ F :=
    { toFun := fun p => p.coeff i.val
      map_zero' := coeff_zero _
      map_add' := fun p q => coeff_add p q _ }
  change c (poly x) = _
  rw [poly,map_sum]
  change ∑ j : Fin k, (C (x (Pi.basisFun F (Fin k) j)) * X ^ j.val).coeff i.val = _
  simp [Fin.val_inj]

theorem injective : Function.Injective (poly (k := k) (F := F)) := by
  intro x y h
  apply (Pi.basisFun F (Fin k)).ext
  intro i
  rw [← recover,← recover,h]

theorem evaluate (x : (Fin k → F) →ₗ[F] F) (a : F) :
    (poly x).eval a = x (column k a) := by
  have hc := (Pi.basisFun F (Fin k)).sum_repr (column k a)
  simp only [Pi.basisFun_repr,column] at hc
  rw [poly,eval_finsetSum]
  refine Eq.trans ?_ (congrArg x hc)
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_mul,eval_C,eval_pow,eval_X,map_smul,smul_eq_mul,mul_comm]

theorem distance [Fintype ι] (α : ι → F) (ha : Function.Injective α)
    {x y : (Fin k → F) →ₗ[F] F} (hne : x ≠ y) :
    (univ.filter fun i => x (column k (α i)) = y (column k (α i))).card ≤ k-1 := by
  refine root_cap α ha _ (fun he => hne (injective he)) (degree x) (degree y) ?_
  intro i hi
  rw [evaluate,evaluate]
  exact (mem_filter.mp hi).2

variable [Fintype ι] [Fintype F]

theorem scalar (α : ι → F) (ha : Function.Injective α) (hn : Fintype.card ι = n)
    (ht : k-1 < T) (cut : n*(T-(k-1)) < L*(T^2-n*(k-1))) :
    ListBound F (fun i => column k (α i)) T (L-1) := by
  intro y
  let D := fun i => column k (α i)
  let s := (maps F (Fin k → F) F).filter (fun v => T ≤ (supp D y v).card)
  apply Nat.le_sub_one_of_lt
  refine rs s (supp D y) hn (fun v hv => (mem_filter.mp hv).2) α ha
    poly injective.injOn (fun v _ => degree v) y ?_ ht cut
  intro v _ i hi
  rw [evaluate]
  exact mem_supp.mp hi

/-- The Fast head supplies the strict scalar cap 2530, expressed as
the non-strict 2529 required by the projection interface. -/
theorem fast (α : ι → F) (ha : Function.Injective α) (hn : Fintype.card ι = 262144) :
    ListBound F (fun i => column 32768 (α i)) 92714 (2530-1) :=
  scalar α ha hn (by decide +kernel) (by decide +kernel)

end CST2.CodeRS
#print axioms CST2.CodeRS.root_cap
#print axioms CST2.CodeRS.rs
#print axioms CST2.CodeRS.degree
#print axioms CST2.CodeRS.recover
#print axioms CST2.CodeRS.injective
#print axioms CST2.CodeRS.evaluate
#print axioms CST2.CodeRS.distance
#print axioms CST2.CodeRS.scalar
#print axioms CST2.CodeRS.fast
