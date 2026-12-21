import CodeBear
import PathOpening

/-! Transfer a full scalar list estimate to a head transcript. Retain
any visible rows, in any order, and allow a surjective linear change of
the column space. A lost message would contradict surjectivity. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.CodeHead
open Tensor CodeRS CodeBear
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

variable {F A : Type} [Field F] [Fintype F]
  [AddCommGroup A] [Module F A] [FiniteDimensional F A]

theorem visible {I J B : Type} [Fintype I] [Fintype J]
    [AddCommGroup B] [Module F B] [FiniteDimensional F B]
    {D : I → A} {D' : J → B} {T L : ℕ} (hl : ListBound F D T L)
    (i : J ↪ I) (transform : A →ₗ[F] B) (hs : Function.Surjective transform)
    (columns : ∀ j, D' j = transform (D (i j))) : ListBound F D' T L := by
  intro y
  let full := Function.extend i y (0 : I → F)
  let pull := fun x : B →ₗ[F] F => x.comp transform
  have inj : Function.Injective pull := by
    intro x z h
    apply LinearMap.ext
    intro b
    obtain ⟨a,rfl⟩ := hs b
    exact LinearMap.congr_fun h a
  refine le_trans (card_le_card_of_injOn pull ?_ inj.injOn) (hl full)
  intro x hx
  refine mem_filter.mpr ⟨mem_maps _,(mem_filter.mp hx).2.trans ?_⟩
  have sub : (supp D' y x).map i ⊆ supp D full (pull x) := by
    intro a ha
    obtain ⟨j,hj,rfl⟩ := mem_map.mp ha
    have h := mem_supp.mp hj
    rw [columns] at h
    exact mem_supp.mpr (h.trans (i.injective.extend_apply y 0 j).symm)
  simpa only [card_map] using card_le_card sub

variable {K C : Type} [Field K] [Algebra F K] [Fintype K] [Fintype C]
  {a b n : ℕ} (o : PathOpening.Transcript F K C a b)

theorem setupOK (D : Fin n → A) (hl : ListBound F D o.T o.L)
    (hq : o.L < Fintype.card F) (i : Fin o.visible ↪ Fin n)
    (transform : A →ₗ[F] (Word Bool b → F)) (hs : Function.Surjective transform)
    (columns : ∀ j, o.D j = transform (D (i j))) : PathOpening.setupOK o :=
  ⟨visible hl i transform hs columns,hq⟩

theorem enough (p g : ℕ) (h : IsPrimitiveRoot (omega F p g) (2^18)) :
    2530 < Fintype.card F := by
  have hc := Fintype.card_le_of_injective _ (distinct F p g h)
  rw [Fintype.card_fin] at hc
  exact lt_of_lt_of_le (by decide) hc

theorem baby [CharP F 2013265921] (ht : o.T = 92714) (hl : o.L = 2530)
    (hq : o.L < Fintype.card F) (i : Fin o.visible ↪ Fin 262144)
    (transform : (Fin 32768 → F) →ₗ[F] (Word Bool b → F)) (hs : Function.Surjective transform)
    (columns : ∀ j, o.D j = transform (column 32768 (points F 2013265921 31 (i j)))) :
    PathOpening.setupOK o := by
  refine setupOK o (fun j => column 32768 (points F 2013265921 31 j)) ?_ hq i transform hs columns
  rw [ht,hl]
  exact fun y => (CodeBear.baby F y).trans (by decide)

theorem koala [CharP F 2130706433] (ht : o.T = 92714) (hl : o.L = 2530)
    (hq : o.L < Fintype.card F) (i : Fin o.visible ↪ Fin 262144)
    (transform : (Fin 32768 → F) →ₗ[F] (Word Bool b → F)) (hs : Function.Surjective transform)
    (columns : ∀ j, o.D j = transform (column 32768 (points F 2130706433 3 (i j)))) :
    PathOpening.setupOK o := by
  refine setupOK o (fun j => column 32768 (points F 2130706433 3 j)) ?_ hq i transform hs columns
  rw [ht,hl]
  exact fun y => (CodeBear.koala F y).trans (by decide)

end CST2.CodeHead
#print axioms CST2.CodeHead.visible
#print axioms CST2.CodeHead.setupOK
#print axioms CST2.CodeHead.enough
#print axioms CST2.CodeHead.baby
#print axioms CST2.CodeHead.koala
