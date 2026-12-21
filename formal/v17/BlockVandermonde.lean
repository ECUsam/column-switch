import BlockRank
import BlockSeed
import CodeFullRS

/-! Appendix D. The Block seed evaluates coefficients at every
sixty-fourth point of the corresponding Fast domain. These points
traverse the subgroup of order 4096. The joint-zero estimate also
holds on every injective Vandermonde domain of sufficient length. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.BlockVandermonde
open CodeProject CodeRank
set_option maxHeartbeats 2400000
set_option maxRecDepth 6200

variable {F J : Type} [Field F]

def matrix (b : ℕ) (α : J → F) : (Fin b → F) →ₗ[F] (J → F) where
  toFun x := encode (fun i => CodeRS.column b (α i)) x
  map_add' x y := by
    funext i
    simp only [encode,Pi.add_apply,smul_add,sum_add_distrib]
  map_smul' c x := by
    funext i
    simp only [encode,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem evaluation (b : ℕ) (α : J → F) (x : Fin b → F) (i : J) :
    matrix b α x i = ∑ j, α i ^ j.val * x j := by
  simp only [matrix,LinearMap.coe_mk,AddHom.coe_mk,encode,CodeRS.column,smul_eq_mul]

variable [Fintype J]

theorem injective {b : ℕ} (hb : 0 < b) (α : J → F) (ha : Function.Injective α)
    (B : Finset J) (hc : B.card = b) (x : Fin b → F)
    (hx : ∀ i ∈ B, matrix b α x i = 0) : x = 0 := by
  by_contra hn
  have sub : B ⊆ zeros (fun i => CodeRS.column b (α i)) x :=
    fun i hi => mem_zeros.mpr (hx i hi)
  have bad := (card_le_card sub).trans (CodeFullRS.zero_cap b α ha x hn)
  omega

theorem arbitrary [Fintype F] {b : ℕ} (hb : 0 < b) (hj : b ≤ Fintype.card J)
    (α : J → F) (ha : Function.Injective α) (S : Finset J) :
    (BlockSeed.zeros (matrix b α) S).card * Fintype.card F ^ (2*S.card) ≤
      Fintype.card F ^ (2*b) :=
  BlockRank.count (matrix b α) hj (injective hb α ha) S

def index (i : Fin 4096) : Fin 262144 := ⟨64*i.val,by omega⟩

theorem index_injective : Function.Injective index := by
  intro i j h
  have e : 64*i.val = 64*j.val := congrArg Fin.val h
  exact Fin.ext (by omega)

variable (F : Type) [Field F]

def points (p g : ℕ) (i : Fin 4096) : F := CodeBear.points F p g (index i)

def seed (p g : ℕ) : (Fin 512 → F) →ₗ[F] (Fin 4096 → F) :=
  matrix 512 (points F p g)

theorem subgroup (p g : ℕ) (i : Fin 4096) :
    points F p g i = (CodeBear.omega F p g ^ 64)^i.val :=
  pow_mul _ _ _

theorem distinct (p g : ℕ) (h : IsPrimitiveRoot (CodeBear.omega F p g) (2^18)) :
    Function.Injective (points F p g) :=
  (CodeBear.distinct F p g h).comp index_injective

variable [Fintype F]

theorem count (p g : ℕ) (h : IsPrimitiveRoot (CodeBear.omega F p g) (2^18))
    (S : Finset (Fin 4096)) :
    (BlockSeed.zeros (seed F p g) S).card * Fintype.card F ^ (2*S.card) ≤
      Fintype.card F ^ (2*512) :=
  arbitrary (b:=512) (by decide) (by rw [Fintype.card_fin];decide)
    _ (distinct F p g h) S

theorem baby [CharP F 2013265921] : BlockSeed.Count (seed F 2013265921 31) 512 :=
  count F 2013265921 31 (CodeBear.baby_root F)

theorem koala [CharP F 2130706433] : BlockSeed.Count (seed F 2130706433 3) 512 :=
  count F 2130706433 3 (CodeBear.koala_root F)

end CST2.BlockVandermonde
#print axioms CST2.BlockVandermonde.evaluation
#print axioms CST2.BlockVandermonde.injective
#print axioms CST2.BlockVandermonde.arbitrary
#print axioms CST2.BlockVandermonde.index_injective
#print axioms CST2.BlockVandermonde.subgroup
#print axioms CST2.BlockVandermonde.distinct
#print axioms CST2.BlockVandermonde.count
#print axioms CST2.BlockVandermonde.baby
#print axioms CST2.BlockVandermonde.koala
