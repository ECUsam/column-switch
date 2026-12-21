import BlockDistribution
import PairRows
import RawProfile

/-! Identify the six-layer Block code with its generator rows. A change
of message basis preserves nonzeroness and a permutation of the output
slots preserves the zero count. Neither map needs to preserve the
physical order of gates. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.BlockIndex
open BlockDistribution BlockMoment CodeProject Tensor
set_option maxHeartbeats 3800000
set_option maxRecDepth 8100

abbrev Twice (M : Type) := M × M
abbrev Message (M : Type) := Twice (Twice (Twice (Twice (Twice (Twice M)))))
abbrev Slopes (F J : Type) :=
  (((((J → F) × (J × Bool → F)) × ((J × Bool) × Bool → F)) ×
    (((J × Bool) × Bool) × Bool → F)) ×
    ((((J × Bool) × Bool) × Bool) × Bool → F)) ×
    (((((J × Bool) × Bool) × Bool) × Bool) × Bool → F)

variable {F : Type} [Field F]

theorem transfer {P O Ω : Type} [Fintype O] [AddCommGroup P] [Module F P]
    (G : Ω → P →ₗ[F] (O → F)) (w : Ω)
    (A : Fin 262144 → Fin 32768 → F)
    (input : (Fin 32768 → F) ≃ₗ[F] P) (index : Fin 262144 ≃ O)
    (encode : ∀ x i, CodeProject.encode A x i = G w (input x) (index i))
    (safe : ¬violates G 36930 w) : DenseRows.zeroCap A 36929 := by
  intro x hx
  have hne : input x ≠ 0 :=
    fun h => hx (input.injective (h.trans (map_zero input).symm))
  by_contra! h
  apply safe
  refine ⟨input x,hne,le_trans h (card_le_card_of_injOn index ?_ index.injective.injOn)⟩
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,(encode x i).symm.trans (mem_filter.mp hi).2⟩

variable {M J : Type} [Fintype F] [Fintype J] [AddCommGroup M] [Module F M]
    (C : M →ₗ[F] (J → F)) (w : Slopes F J)
    (A : Fin 262144 → Fin 32768 → F)
    (input : (Fin 32768 → F) ≃ₗ[F] Message M) (index : Fin 262144 ≃ Output J)
    (encode : ∀ x i, CodeProject.encode A x i = code C w (input x) (index i))
    (safe : ¬violates (code C) 36930 w)

include input index encode safe in
theorem scalar : CodeProject.scalarList A 98424 2455 :=
  PairRows.block A (transfer (code C) w A input index encode safe)

include input index encode safe in
theorem head {K B : Type} [Field K] [Algebra F K] [Fintype K] [Fintype B] {a b : ℕ}
    (o : PathOpening.Transcript F K B a b) (ht : o.T = 98424) (hl : o.L = 2455)
    (hq : o.L < Fintype.card F) (visible : Fin o.visible ↪ Fin 262144)
    (transform : (Fin 32768 → F) →ₗ[F] (Word Bool b → F))
    (hs : Function.Surjective transform) (cols : ∀ j, o.D j = transform (A (visible j))) :
    RawProfile.Head o := by
  refine RawProfile.Head.generated A ?_ hq visible transform hs cols
  rw [ht,hl]
  exact scalar C w A input index encode safe

end CST2.BlockIndex
#print axioms CST2.BlockIndex.transfer
#print axioms CST2.BlockIndex.scalar
#print axioms CST2.BlockIndex.head
