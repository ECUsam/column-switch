import ProductAverage
import Mathlib.Data.Fintype.BigOperators

/-! Independent uniform trials on one selected set of row positions, then a
union bound over an arbitrary finite cover. The latter allows overlaps. -/
open Finset
open scoped Classical
namespace CST2.V16Races
open ProductAverage
set_option maxHeartbeats 1500000

theorem hits {B : Type} [Fintype B] [Nonempty B] {n : ℕ}
    (s : Finset (Fin n)) (P : B → Prop) :
    prob (fun w : Fin n → B => ∀ i ∈ s, P (w i)) ≤ (prob P)^s.card := by
  let R := univ.filter P
  let T := fun w : Fin n → B => ∀ i ∈ s, P (w i)
  let A := @Finset.filter _ T (fun _ => Classical.propDecidable _) univ
  let encode : A → (s → R) × (↥(sᶜ : Finset (Fin n)) → B) := fun w =>
    (fun i => ⟨w.val i, mem_filter.mpr ⟨mem_univ _,
       ((@mem_filter _ T (fun _ => Classical.propDecidable _) _ _).mp w.property).2 i i.property⟩⟩,
      fun i => w.val i)
  have hi : Function.Injective encode := by
    intro x y hxy
    apply Subtype.ext
    funext i
    by_cases his : i ∈ s
    · exact congrArg Subtype.val (congrFun (congrArg Prod.fst hxy) ⟨i,his⟩)
    · exact congrFun (congrArg Prod.snd hxy) ⟨i,mem_compl.mpr his⟩
  have hc := Fintype.card_le_of_injective encode hi
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,
    Fintype.card_coe,Fintype.card_coe,Fintype.card_coe,card_compl,Fintype.card_fin n] at hc
  have hs : s.card ≤ n := by simpa using card_le_univ s
  have hn : 0 < (Fintype.card (Fin n → B) : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hb : 0 < (Fintype.card B : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold prob
  rw [div_pow,div_le_div_iff₀ hn (pow_pos hb _)]
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (pow_nonneg hb.le _)) ?_
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
    Nat.cast_pow,mul_assoc,← pow_add,Nat.sub_add_cancel hs]

theorem family {B I : Type} [Fintype B] [Nonempty B] (s : Finset I)
    (bad : B → Prop) (P : I → B → Prop) (p : ℚ)
    (cover : ∀ w, bad w → ∃ i ∈ s, P i w) (hp : ∀ i ∈ s, prob (P i) ≤ p) :
    prob bad ≤ (s.card : ℚ)*p := by
  let E (i : I) := univ.filter (P i)
  have sub : univ.filter bad ⊆ s.biUnion E := by
    intro w hw
    obtain ⟨i,hi,h⟩ := cover w (mem_filter.mp hw).2
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have hb : 0 < (Fintype.card B : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  apply (div_le_iff₀ hb).mpr
  refine (Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _i ∈ s, p * Fintype.card B :=
      sum_le_sum (fun i hi => (div_le_iff₀ hb).mp (hp i hi))
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_assoc]

end CST2.V16Races
