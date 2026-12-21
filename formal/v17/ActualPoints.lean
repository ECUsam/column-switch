import Exceptional

/-! Appendix A.3. The full exceptional set is determined by a frozen
pair of half-tables, independently of the seed and the reply. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.ActualPoints
open RankFilter
set_option maxHeartbeats 700000

variable {E V I U : Type} [Field E] [AddCommGroup V] [Module E V]
  [AddCommGroup U] [Module E U] [Fintype I] [Fintype V]
  {D : I → V →ₗ[E] U} {F₀ F₁ : I → U} {present : Finset I} {Z T L : ℕ}

/-- Simultaneous list bound for every whole-leaf center on the given mask. -/
def ListBound (D : I → V →ₗ[E] U) (present : Finset I) (T L : ℕ) : Prop :=
  ∀ F : I → U, (univ.filter fun y : V =>
    T ≤ (univ.filter fun i => i ∈ present ∧ D i y = F i).card).card ≤ L

variable [Fintype E]

def points (D : I → V →ₗ[E] U) (F₀ F₁ : I → U) (present : Finset I) (T : ℕ) :
    Finset (E × V) :=
  univ.filter fun p => p.1 ≠ 0 ∧ p.1 ≠ 1 ∧
    T ≤ (univ.filter fun i => Affine.hit Prod.fst Prod.snd D F₀ F₁ present i p).card ∧
    Affine.NoLift Prod.fst Prod.snd D F₀ F₁ present p

theorem mem_points {p : E × V} :
    p ∈ points D F₀ F₁ present T ↔ p.1 ≠ 0 ∧ p.1 ≠ 1 ∧
      T ≤ (univ.filter fun i => Affine.hit Prod.fst Prod.snd D F₀ F₁ present i p).card ∧
      Affine.NoLift Prod.fst Prod.snd D F₀ F₁ present p := by
  simp only [points, mem_filter, mem_univ, true_and]

theorem off (x : points D F₀ F₁ present T) : x.val.1 ≠ 0 ∧ x.val.1 ≠ 1 :=
  ⟨(mem_points.mp x.property).1, (mem_points.mp x.property).2.1⟩

/-- At a fixed challenge, different points necessarily have distinct
messages. Their projected center is fixed before invoking the list cap. -/
theorem fiber (F₀ F₁ : I → U) (hl : ListBound D present T L) (a : E) :
    (univ.filter fun x : points D F₀ F₁ present T => x.val.1 = a).card ≤ L := by
  refine le_trans ?_ (hl (fun i => (1-a) • F₀ i + a • F₁ i))
  apply card_le_card_of_injOn (fun x => x.val.2)
  · intro x hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [← (mem_filter.mp hx).2]
    refine (mem_points.mp x.property).2.2.1.trans (card_le_card ?_)
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
  · intro x hx y hy hxy
    exact Subtype.ext (Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) hxy)

/-- No distinctness hypothesis on the challenges is needed before
selecting witnesses. The only population inputs are the code bounds. -/
theorem data (F₀ F₁ : I → U) (hZT : Z < T) (hT : T ≤ Fintype.card I)
    (hdist : Dist D Z) (hl : ListBound D present T L) :
    Exceptional.Data (fun x : points D F₀ F₁ present T => x.val.1)
      (fun x => x.val.2) D F₀ F₁ present Z T L where
  hZT := hZT
  hT := hT
  near := fun x => (mem_points.mp x.property).2.2.1
  noLift := fun x => (mem_points.mp x.property).2.2.2
  dist := hdist
  list := fiber F₀ F₁ hl

end CST2.ActualPoints
#print axioms CST2.ActualPoints.mem_points
#print axioms CST2.ActualPoints.off
#print axioms CST2.ActualPoints.fiber
#print axioms CST2.ActualPoints.data
