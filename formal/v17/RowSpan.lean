import RankGrowth
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Prod

/-! Ordinary and augmented ranks in Lemma A.1. The dimension of a space of
scalar coordinate functions equals the rank of the underlying vectors. -/
open Module
noncomputable section
namespace CST2.RowSpan
open Growth

variable {P V E : Type} [Field E] [AddCommGroup V] [Module E V]

def evalMap (E : Type) [Field E] [Module E V] (v : P → V) :
    Dual E V →ₗ[E] (P → E) where
  toFun ℓ x := ℓ (v x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rows (E : Type) [Field E] [Module E V] (v : P → V) :=
  LinearMap.range (evalMap E v)

theorem eval_mem (v : P → V) (ℓ : V →ₗ[E] E) :
    (fun x => ℓ (v x)) ∈ rows E v := ⟨ℓ, rfl⟩

theorem kernel (E : Type) [Field E] [Module E V] (v : P → V) :
    LinearMap.ker (evalMap E v) = (Submodule.span E (Set.range v)).dualAnnihilator := by
  ext ℓ
  rw [LinearMap.mem_ker, Submodule.mem_dualAnnihilator]
  constructor
  · intro h
    have hle : Submodule.span E (Set.range v) ≤ LinearMap.ker ℓ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,rfl⟩
      exact LinearMap.mem_ker.mpr (congrFun h x)
    exact fun _ hw => LinearMap.mem_ker.mp (hle hw)
  · intro h
    funext x
    exact h _ (Submodule.subset_span (Set.mem_range_self x))

theorem dim_rows (E : Type) [Field E] [Module E V] [FiniteDimensional E V] (v : P → V) :
    finrank E (rows E v) = finrank E (Submodule.span E (Set.range v)) := by
  have h := (evalMap E v).finrank_range_add_finrank_ker
  rw [kernel, Subspace.dual_finrank_eq] at h
  exact Nat.add_right_cancel (h.trans
    (Subspace.finrank_add_finrank_dualAnnihilator_eq _).symm)

def doubled (r : P → E) (v : P → V) (x : P) : V × V := (v x, r x • v x)

theorem aug_rows (r : P → E) (v : P → V) :
    aug r (rows E v) = rows E (doubled r v) := by
  apply le_antisymm
  · apply sup_le
    · rintro _ ⟨ℓ,rfl⟩
      exact ⟨ℓ.comp (LinearMap.fst E V V),rfl⟩
    · rintro _ ⟨_,⟨ℓ,rfl⟩,rfl⟩
      refine ⟨ℓ.comp (LinearMap.snd E V V),?_⟩
      funext x
      change ℓ (r x • v x) = r x * ℓ (v x)
      rw [map_smul, smul_eq_mul]
  · rintro _ ⟨ℓ,rfl⟩
    let f := ℓ.comp (LinearMap.inl E V V)
    let g := ℓ.comp (LinearMap.inr E V V)
    refine Submodule.mem_sup.mpr ⟨_,eval_mem v f,_,Submodule.mem_map.mpr
      ⟨_,eval_mem v g,rfl⟩,?_⟩
    funext x
    change ℓ (v x, 0) + r x * ℓ (0, v x) = ℓ (v x, r x • v x)
    rw [← smul_eq_mul, ← map_smul, ← map_add]
    simp

def point (r : P → E) (y : P → V) (x : P) : E × E × V := (1, r x, y x)

def space (r : P → E) (y : P → V) := rows E (point r y)

theorem one_mem (r : P → E) (y : P → V) :
    (1 : P → E) ∈ space r y := ⟨LinearMap.fst E E (E × V), rfl⟩

theorem coord_mem (r : P → E) (y : P → V) :
    r ∈ space r y :=
  ⟨(LinearMap.fst E E V).comp (LinearMap.snd E E (E × V)), rfl⟩

theorem msg_mem (r : P → E) (y : P → V) (ℓ : V →ₗ[E] E) :
    (fun x => ℓ (y x)) ∈ space r y :=
  ⟨ℓ.comp ((LinearMap.snd E E V).comp (LinearMap.snd E E (E × V))), rfl⟩

/-- Separate a nonzero vector from zero using the full algebraic dual. -/
theorem dual_zero {w : V} (h : ∀ ℓ : V →ₗ[E] E, ℓ w = 0) : w = 0 := by
  apply (Submodule.mem_bot E).mp
  exact (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp (fun ℓ _ => h ℓ)

end CST2.RowSpan
#print axioms CST2.RowSpan.eval_mem
#print axioms CST2.RowSpan.kernel
#print axioms CST2.RowSpan.dim_rows
#print axioms CST2.RowSpan.aug_rows
#print axioms CST2.RowSpan.one_mem
#print axioms CST2.RowSpan.coord_mem
#print axioms CST2.RowSpan.msg_mem
#print axioms CST2.RowSpan.dual_zero
