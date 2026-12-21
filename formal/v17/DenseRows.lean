import DenseCode
import CodeProject

/-! Transfer the integer certificate to the exact generator-row interface
used by the scalar-to-interleaved reduction. The input caps concern
only scalar encoded differences, before any center is chosen. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.DenseRows
open CodeProject
set_option maxHeartbeats 2200000
set_option maxRecDepth 5600

variable {F : Type} [Field F] {n k T L Z D : ℕ}

def generator (A : Fin n → Fin k → F) : (Fin k → F) →ₗ[F] (Fin n → F) where
  toFun := encode A
  map_add' x y := by
    funext i
    simp only [encode,Pi.add_apply,smul_add,sum_add_distrib]
  map_smul' a x := by
    funext i
    simp only [encode,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl (fun _ _ => mul_left_comm ..)

def zeroCap (A : Fin n → Fin k → F) (Z : ℕ) : Prop :=
  ∀ u : Fin k → F, u ≠ 0 → (univ.filter fun i => encode A u i = 0).card ≤ Z

def scoreCap (A : Fin n → Fin k → F) (D : ℕ) : Prop :=
  ∀ u v : Fin k → F, u ≠ 0 → (∀ a : F, v ≠ a • u) →
    (∑ i : Fin n, (3 - (({0,encode A u i,encode A v i} : Finset F).card:ℤ))) ≤ D

variable [Fintype F]

theorem scalar (A : Fin n → Fin k → F) (hz : zeroCap A Z) (hd : scoreCap A D)
    (cert : DenseList.gap L n Z D T = true) : scalarList A T L := by
  intro y
  refine DenseCode.bound (generator A) (candidates A (fun _ => True) y T)
    (hits A (fun _ => True) y) (Fintype.card_fin n) cert
    (fun _ hx => mem_candidates.mp hx) ?_ hz hd
  intro x _ z _ i hx hz'
  exact (mem_hits.mp hx).2.trans (mem_hits.mp hz').2.symm

theorem head (A : Fin 65536 → Fin 16384 → F) (hz : zeroCap A 18432)
    (hd : scoreCap A 39936) : CodeProject.scalarList A 32318 2530 :=
  scalar A hz hd DenseList.head

theorem middle (A : Fin 32768 → Fin 2048 → F) (hz : zeroCap A 2432)
    (hd : scoreCap A 5120) : CodeProject.scalarList A 7800 2530 :=
  scalar A hz hd DenseList.middle

theorem last (A : Fin 8192 → Fin 256 → F) (hz : zeroCap A 304)
    (hd : scoreCap A 640) : CodeProject.scalarList A 1362 2530 :=
  scalar A hz hd DenseList.last

theorem interleaved {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [Fintype U] (A : Fin n → Fin k → F) (hz : zeroCap A Z) (hd : scoreCap A D)
    (cert : DenseList.gap L n Z D T = true) (hq : L.choose 2 < Fintype.card F)
    (present : Fin n → Prop) (y : Fin n → U) :
    (candidates A present y T).card < L :=
  CodeProject.list_strict (scalar A hz hd cert) hq present y

end CST2.DenseRows
#print axioms CST2.DenseRows.scalar
#print axioms CST2.DenseRows.head
#print axioms CST2.DenseRows.middle
#print axioms CST2.DenseRows.last
#print axioms CST2.DenseRows.interleaved
