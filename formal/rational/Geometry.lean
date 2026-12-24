import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Prod

/-! Section 4.1. Affine records and their projected image lines.
The original ambient space here is already scalar-extended. A degree bound
in this larger space suffices, avoiding any need to descend an intersection. -/
open Module Finset
open scoped Classical
noncomputable section
namespace CST2.Geometry

variable {E U I R T N : Type} [Field E] [AddCommGroup U] [Module E U]
  (X : R → I → U) (D : R → Submodule E U)

/-- Each column independently varies along the same direction. -/
def orig (r : R) (Z : I → U) : Prop := ∀ i, Z i - X r i ∈ D r

/-- Two distinct directions cannot have two common matrices. -/
theorem unique (S : Finset R) (hd : ∀ r ∈ S, finrank E (D r) = 1) :
    ∀ i ∈ S, ∀ j ∈ S, D i ≠ D j → ∀ x x',
    orig X D i x → orig X D j x → orig X D i x' → orig X D j x' → x = x' := by
  intro i hi j hj hne x x' hxi hxj hyi hyj
  funext k
  by_contra h
  have hsub : x k - x' k ≠ 0 := sub_ne_zero.mpr h
  have hu : x k - x' k ∈ D i := by simpa using (D i).sub_mem (hxi k) (hyi k)
  have hv : x k - x' k ∈ D j := by simpa using (D j).sub_mem (hxj k) (hyj k)
  exact hne ((eq_span_singleton_of_mem_of_finrank_eq_one (hd i hi) hu hsub).trans
    (eq_span_singleton_of_mem_of_finrank_eq_one (hd j hj) hv hsub).symm)

/-- Distinct directions need distinct nonzero residual columns. -/
theorem cap [Fintype N] (S : Finset R) (hd : ∀ r ∈ S, finrank E (D r) = 1)
    (Y : N → U) (eval : (I → U) → N → U)
    (witness : ∀ r ∈ S, ∀ Z, orig X D r Z →
      ∃ j, Y j - eval Z j ≠ 0 ∧ Y j - eval Z j ∈ D r) :
    ∀ Z, ((S.filter fun r => orig X D r Z).image D).card ≤ Fintype.card N := by
  intro Z
  let dir := fun j => Submodule.span E {Y j - eval Z j}
  have hsub : (S.filter fun r => orig X D r Z).image D ⊆ univ.image dir := by
    intro W hW
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hW
    obtain ⟨hs,ho⟩ := mem_filter.mp hr
    obtain ⟨j,hne,hm⟩ := witness r hs Z ho
    exact mem_image.mpr ⟨j,mem_univ _,(eq_span_singleton_of_mem_of_finrank_eq_one
       (hd r hs) hm hne).symm⟩
  exact (card_le_card hsub).trans (card_image_le.trans (le_of_eq card_univ))

/-- Translation along these linear directions preserves concurrency. -/
def concurrent (A B C : Submodule E U) : Submodule E (U × U × U) where
  carrier := {p | ∃ y, y - p.1 ∈ A ∧ y - p.2.1 ∈ B ∧ y - p.2.2 ∈ C}
  zero_mem' := ⟨0, by simp, by simp, by simp⟩
  add_mem' := by
    rintro p q ⟨u,ha,hb,hc⟩ ⟨v,ha',hb',hc'⟩
    refine ⟨u+v, ?_, ?_, ?_⟩
    · simpa only [Prod.fst_add,add_sub_add_comm] using A.add_mem ha ha'
    · simpa only [Prod.fst_add,Prod.snd_add,add_sub_add_comm] using B.add_mem hb hb'
    · simpa only [Prod.snd_add,add_sub_add_comm] using C.add_mem hc hc'
  smul_mem' := by
    rintro c p ⟨u,ha,hb,hc⟩
    refine ⟨c • u, ?_, ?_, ?_⟩
    · change c • u - c • p.1 ∈ A
      rw [← smul_sub]
      exact A.smul_mem c ha
    · change c • u - c • p.2.1 ∈ B
      rw [← smul_sub]
      exact B.smul_mem c hb
    · change c • u - c • p.2.2 ∈ C
      rw [← smul_sub]
      exact C.smul_mem c hc

variable [Fintype I] (h : T → I → E)

def line (t : T) (r : R) (y : U) : Prop :=
  y - (∑ i, h t i • X r i) ∈ D r

/-- A single scalar equation detects a new triple, even if the common
point may depend on the evaluation seed. -/
theorem triple_witness (r s k : R)
    (hno : ¬ ∃ Z, orig X D r Z ∧ orig X D s Z ∧ orig X D k Z) :
    ∃ w : I → E, w ≠ 0 ∧ ∀ t y,
      line X D h t r y → line X D h t s y → line X D h t k y →
      ∑ i, h t i * w i = 0 := by
  let P := concurrent (D r) (D s) (D k)
  let v := fun i => (X r i, X s i, X k i)
  have hex : ∃ i, v i ∉ P := by
    by_contra! hall
    have hcol : ∀ i, ∃ u, u - X r i ∈ D r ∧ u - X s i ∈ D s ∧ u - X k i ∈ D k :=
      fun i => hall i
    choose Z hZ using hcol
    exact hno ⟨Z, fun i => (hZ i).1, fun i => (hZ i).2.1, fun i => (hZ i).2.2⟩
  obtain ⟨i,hi⟩ := hex
  obtain ⟨f,hf,hker⟩ := P.exists_dual_map_eq_bot_of_notMem hi inferInstance
  refine ⟨fun j => f (v j), fun hzero => hf (congrFun hzero i), ?_⟩
  intro t y hr hs hk
  unfold line at hr hs hk
  have hmem : (∑ j, h t j • v j) ∈ P := by
    refine ⟨y, ?_, ?_, ?_⟩
    · simpa only [Prod.fst_sum,v,Prod.smul_mk] using hr
    · simpa only [Prod.fst_sum,Prod.snd_sum,v,Prod.smul_mk] using hs
    · simpa only [Prod.snd_sum,v,Prod.smul_mk] using hk
  have hzero := Submodule.mem_map_of_mem (f := f) hmem
  rw [hker, Submodule.mem_bot, map_sum] at hzero
  simpa only [map_smul,smul_eq_mul] using hzero

theorem triple_bound [Fintype T] {Q b : ℕ}
    (hz : ∀ w : I → E, w ≠ 0 →
      Q * (univ.filter fun t => ∑ i, h t i * w i = 0).card ≤ b * Fintype.card T)
    (r s k : R)
    (hno : ¬ ∃ Z, orig X D r Z ∧ orig X D s Z ∧ orig X D k Z) :
    Q * (univ.filter fun t => ∃ y, line X D h t r y ∧ line X D h t s y ∧
      line X D h t k y).card ≤ b * Fintype.card T := by
  obtain ⟨w,hw,he⟩ := triple_witness X D h r s k hno
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (hz w hw)
  intro t ht
  obtain ⟨hm,y,hr,hs,hk⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨hm,he t y hr hs hk⟩


/-- A linear encoding inherits the column-wise direction restriction. -/
theorem cap_linear [Fintype N] (S : Finset R)
    (hd : ∀ r ∈ S, finrank E (D r) = 1)
    (Y : N → U) (G : N → I → E) (cols : R → Finset N)
    (residual : ∀ r ∈ S, ∀ j ∈ cols r, Y j - ∑ i, G j i • X r i ∈ D r)
    (obstruction : ∀ r ∈ S, ∀ Z : I → U, ∃ j ∈ cols r, Y j ≠ ∑ i, G j i • Z i) :
    ∀ Z, ((S.filter fun r => orig X D r Z).image D).card ≤ Fintype.card N := by
  apply cap X D S hd Y (fun Z j => ∑ i, G j i • Z i)
  intro r hr Z hZ
  obtain ⟨j, hj, hn⟩ := obstruction r hr Z
  refine ⟨j,sub_ne_zero.mpr hn,?_⟩
  have hdiff : (∑ i, G j i • (Z i - X r i)) ∈ D r :=
    (D r).sum_mem fun i _ => (D r).smul_mem _ (hZ i)
  simp only [smul_sub, Finset.sum_sub_distrib] at hdiff
  simpa using (D r).sub_mem (residual r hr j hj) hdiff

/-- A nonzero column relation in the residual space obstructs simultaneous
interpolation even over the challenge field. -/
theorem obstruction_of_relation (Y : N → U) (G : N → I → E) (C : Finset N)
    (α : N → E) (rel : ∀ i, ∑ j ∈ C, α j * G j i = 0)
    (hne : ∑ j ∈ C, α j • Y j ≠ 0) :
    ∀ Z : I → U, ∃ j ∈ C, Y j ≠ ∑ i, G j i • Z i := by
  intro Z
  by_contra! h
  apply hne
  calc
    _ = ∑ j ∈ C, α j • ∑ i, G j i • Z i := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [h j hj]
    _ = ∑ i, (∑ j ∈ C, α j * G j i) • Z i := by
      simp only [Finset.smul_sum, Finset.sum_smul, smul_smul]
      rw [Finset.sum_comm]
    _ = 0 := by simp [rel]

end CST2.Geometry
#print axioms CST2.Geometry.cap_linear
#print axioms CST2.Geometry.obstruction_of_relation

#print axioms CST2.Geometry.unique
#print axioms CST2.Geometry.cap
#print axioms CST2.Geometry.triple_witness
#print axioms CST2.Geometry.triple_bound
