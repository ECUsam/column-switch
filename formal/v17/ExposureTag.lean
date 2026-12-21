import BlockRank
import Mathlib.Data.Fintype.EquivFin

/-! E.2, diagonal seeds. For a fixed pre-transform vector, complete
its zero set to b rows. At those zero coordinates record the diagonal
entries, and on the other chosen rows record the seed evaluations.
The vector and this b-symbol tag determine the message and diagonal. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.ExposureTag
set_option maxHeartbeats 2200000
set_option maxRecDepth 5800

variable {F M J : Type} [Field F] [AddCommGroup M] [Module F M]
    (E : M →ₗ[F] (J → F))

abbrev Active (M : Type) [Zero M] := {x : M // x ≠ 0}

def output (x : Active M) (a : J → Fˣ) (j : J) : F :=
  (a j : F) * E x.val j

def Full (b : ℕ) : Prop :=
  ∀ B : Finset J, B.card = b → ∀ x : M, (∀ i ∈ B, E x i = 0) → x = 0

theorem zero (x : Active M) (a : J → Fˣ) (j : J) :
    output E x a j = 0 ↔ E x.val j = 0 := by
  simp only [output,mul_eq_zero,Units.ne_zero,false_or]

variable [Fintype J] {b : ℕ}

def blanks (y : J → F) : Finset J := univ.filter fun j => y j = 0

theorem few (rank : Full E b) (x : Active M) (a : J → Fˣ) :
    (blanks (output E x a)).card < b := by
  by_contra! ge
  obtain ⟨B,sub,hc⟩ := exists_subset_card_eq ge
  exact x.property (rank B hc x.val fun i hi =>
    (zero E x a i).mp (mem_filter.mp (sub hi)).2)

def entry (y : J → F) (x : Active M) (a : J → Fˣ) (j : J) : F :=
  if y j = 0 then (a j : F) else E x.val j

omit [Fintype J] in
theorem unique (rank : Full E b) (y : J → F) {B : Finset J}
    (hc : B.card = b) (hb : ∀ i, y i = 0 → i ∈ B)
    (x z : Active M) (a d : J → Fˣ) (hx : output E x a = y)
    (hz : output E z d = y) (same : ∀ i ∈ B, entry E y x a i = entry E y z d i) :
    x = z ∧ a = d := by
  have ex : x = z := by
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply rank B hc
    intro i hi
    rw [map_sub,Pi.sub_apply,sub_eq_zero]
    by_cases h : y i = 0
    · exact ((zero E x a i).mp ((congrFun hx i).trans h)).trans
        ((zero E z d i).mp ((congrFun hz i).trans h)).symm
    · simpa only [entry,ite_eq_right h] using same i hi
  subst z
  refine ⟨rfl,?_⟩
  funext i
  apply Units.ext
  by_cases h : y i = 0
  · simpa only [entry,ite_eq_left h] using same i (hb i h)
  · have hn : E x.val i ≠ 0 := fun he => h ((congrFun hx i).symm.trans
      ((zero E x a i).mpr he))
    exact mul_right_cancel₀ hn (congrFun (hx.trans hz.symm) i)

theorem coding (hb : b ≤ Fintype.card J) (rank : Full E b) (y : J → F) :
    ∃ tag : Active M → (J → Fˣ) → Fin b → F,
      ∀ x z a d, output E x a = y → output E z d = y →
        tag x a = tag z d → x = z ∧ a = d := by
  by_cases h : (blanks y).card < b
  · obtain ⟨B,sub,_,hc⟩ := exists_subsuperset_card_eq (subset_univ (blanks y)) h.le
      (show b ≤ (univ : Finset J).card by rwa [card_univ])
    let e : Fin b ≃ B := Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,hc])
    refine ⟨fun x a j => entry E y x a (e j).val,?_⟩
    intro x z a d hx hz same
    apply unique E rank y hc (fun i hi => sub (mem_filter.mpr ⟨mem_univ _,hi⟩)) x z a d hx hz
    intro i hi
    have eq := congrFun same (e.symm ⟨i,hi⟩)
    simpa only [Equiv.apply_symm_apply] using eq
  · refine ⟨fun _ _ => 0,?_⟩
    intro x z a d hx _ _
    exact (h (hx ▸ few E rank x a)).elim

end CST2.ExposureTag
#print axioms CST2.ExposureTag.zero
#print axioms CST2.ExposureTag.few
#print axioms CST2.ExposureTag.unique
#print axioms CST2.ExposureTag.coding
