import CodeBear
import CodeSimultaneous

/-! On the two actual Fast domains, derive distance, strict list and
linear recovery simultaneously. A characteristic assumption already
implies the field-size condition, including for extension alphabets. -/
open Module Finset
open scoped Classical
noncomputable section
namespace CST2.CodeFullRS
open CodeProject CodeRank CodeSimultaneous CodeRS
set_option maxHeartbeats 2300000
set_option maxRecDepth 5200

variable {F I : Type} [Field F] [Fintype I]

theorem zero_cap (k : ℕ) (α : I → F) (ha : Function.Injective α) :
    scalarZeros (fun i => column k (α i)) (k-1) := by
  intro x hx
  let e := asMap F (Fin k) F
  have hn : e x ≠ e 0 := fun h => hx (e.injective h)
  refine le_trans (card_le_card ?_) (CodeRS.distance α ha hn)
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have h := mem_zeros.mp hi
  unfold encode at h
  dsimp only [e]
  rw [asMap_eval,asMap_eval,h]
  simp

variable [Fintype F]

theorem cardinal (F : Type) [Field F] [Fintype F] (p : ℕ) [CharP F p] :
    p ≤ Fintype.card F := by
  have hi : Function.Injective (fun i : Fin p => (i.val : F)) := by
    intro i j h
    exact Fin.ext (CharP.natCast_injOn_Iio F p i.isLt j.isLt h)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hi

variable (K C : Type) [Field K] [Algebra F K] [Fintype K] [Fintype C]

theorem full (α : Fin 262144 → F) (ha : Function.Injective α)
    (hq : Nat.choose 2530 2 < Fintype.card F) :
    bounds (fun i => column 32768 (α i)) (C → K) 32767 92714 2530 :=
  from_functionals K C (zero_cap 32768 α ha) (CodeRS.fast α ha (Fintype.card_fin _))
    (by decide) hq

theorem baby [CharP F 2013265921] :
    bounds (fun i => column 32768 (CodeBear.points F 2013265921 31 i))
      (C → K) 32767 92714 2530 := by
  refine full K C _ (CodeBear.distinct F _ _ (CodeBear.baby_root F))
    (lt_of_lt_of_le ?_ (cardinal F 2013265921))
  rw [Nat.choose_two_right]
  decide +kernel

theorem koala [CharP F 2130706433] :
    bounds (fun i => column 32768 (CodeBear.points F 2130706433 3 i))
      (C → K) 32767 92714 2530 := by
  refine full K C _ (CodeBear.distinct F _ _ (CodeBear.koala_root F))
    (lt_of_lt_of_le ?_ (cardinal F 2130706433))
  rw [Nat.choose_two_right]
  decide +kernel

end CST2.CodeFullRS
#print axioms CST2.CodeFullRS.zero_cap
#print axioms CST2.CodeFullRS.cardinal
#print axioms CST2.CodeFullRS.full
#print axioms CST2.CodeFullRS.baby
#print axioms CST2.CodeFullRS.koala
