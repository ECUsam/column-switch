import ExposureRule
import Mathlib.Tactic.FinCases

/-! Appendix E.2. A charged point lies on a singular line. On each
such line there is at most one charged point in a fixed translate of
a proper one-dimensional direction. In particular this treats the
zero translate and its exceptional origin without a genericity premise. -/
open Finset Module
open scoped Classical
noncomputable section
namespace CST2.ExposureLines
open ExposureRule TensorPlane
set_option maxHeartbeats 1900000
set_option maxRecDepth 6800

variable {F : Type} [Field F]

theorem line_dim (W : Submodule F (F × F)) (hb : W ≠ ⊥) (ht : W ≠ ⊤) :
    finrank F W = 1 := by
  have lt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr ht)
  rw [finrank_top,finrank_prod,finrank_self] at lt
  have le := Submodule.one_le_finrank_iff.mpr hb
  omega

theorem scalar_cases (W : Submodule F F) : W = ⊥ ∨ W = ⊤ := by
  by_cases h : W = ⊤
  · exact Or.inr h
  left
  have lt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr h)
  rw [finrank_top,finrank_self] at lt
  exact Submodule.finrank_eq_zero.mp (by omega)

def axis (F : Type) [Field F] (i : Fin 3) : Submodule F (F × F) :=
  if i = 0 then LinearMap.ker (LinearMap.fst F F F)
  else if i = 1 then LinearMap.ker (LinearMap.snd F F F)
  else LinearMap.ker (LinearMap.fst F F F - LinearMap.snd F F F)

theorem proper (F : Type) [Field F] (i : Fin 3) : axis F i ≠ ⊤ := by
  intro he
  have a : ((1,0) : F × F) ∈ axis F i := he.symm ▸ Submodule.mem_top
  have b : ((0,1) : F × F) ∈ axis F i := he.symm ▸ Submodule.mem_top
  fin_cases i <;> simp [axis,LinearMap.mem_ker] at a b

theorem singular (F : Type) [Field F] (i : Fin 3) : special (axis F i) := by
  fin_cases i
  · exact Or.inl fun z hz => by simpa [axis,LinearMap.mem_ker] using hz
  · exact Or.inr (Or.inl fun z hz => by simpa [axis,LinearMap.mem_ker] using hz)
  · exact Or.inr (Or.inr fun z hz => by simpa [axis,LinearMap.mem_ker,sub_eq_zero] using hz)

theorem equal_line {W H : Submodule F (F × F)} (hw : W ≠ ⊤) (hh : H ≠ ⊤)
    {z : F × F} (hz : z ≠ 0) (zw : z ∈ W) (zh : z ∈ H) : W = H := by
  have hb (A : Submodule F (F × F)) (ha : z ∈ A) : A ≠ ⊥ := by
    intro e
    rw [e,Submodule.mem_bot] at ha
    exact hz ha
  have hi : z ∈ W ⊓ H := ⟨zw,zh⟩
  have he : W ⊓ H ≠ ⊤ := fun ht => hw (top_unique (ht ▸ (inf_le_left : W ⊓ H ≤ W)))
  have hr := line_dim _ (hb _ hi) he
  have h₁ : W ⊓ H = W := by
    by_contra hn
    have lt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left hn)
    rw [hr,line_dim _ (hb _ zw) hw] at lt
    exact (lt_irrefl _) lt
  have h₂ : W ⊓ H = H := by
    by_contra hn
    have lt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_right hn)
    rw [hr,line_dim _ (hb _ zh) hh] at lt
    exact (lt_irrefl _) lt
  exact h₁.symm.trans h₂

variable [DecidableEq F]

theorem cap (W : Submodule F (F × F)) (ht : W ≠ ⊤) (z : F × F) : pair W z ≤ 1 := by
  have hs := TensorPlane.cap z
  unfold pair
  rw [ite_eq_right ht]
  by_cases hz : z = (0,0)
  · subst z
    have h0 : ((0,0) : F × F) ∈ W := W.zero_mem
    rw [ite_eq_left h0]
    split_ifs <;> omega
  · have hne := mt (TensorPlane.top z).mp hz
    split_ifs <;> omega

theorem covered {W : Submodule F (F × F)} {z : F × F} (hp : pair W z = 1) :
    ∃ i : Fin 3, z ∈ axis F i := by
  by_cases hx : z.1 = 0
  · exact ⟨0,by simpa [axis,LinearMap.mem_ker] using hx⟩
  by_cases hy : z.2 = 0
  · exact ⟨1,by simpa [axis,LinearMap.mem_ker] using hy⟩
  by_cases he : z.1 = z.2
  · exact ⟨2,by simpa [axis,LinearMap.mem_ker,sub_eq_zero] using he⟩
  have hz : z ≠ (0,0) := fun h => hx (congrArg Prod.fst h)
  have e : score z = 0 := by simp [score,hz,hx,hy,he]
  unfold pair at hp
  rw [e] at hp
  split_ifs at hp; omega

theorem origin {W : Submodule F (F × F)} (hb : W ≠ ⊥) (ht : W ≠ ⊤)
    (hs : special W) {z : F × F} (hz : z ∈ W) (h : pair W z = 1) : z = (0,0) := by
  rw [pair,ite_eq_right hb,ite_eq_right ht,ite_eq_left hs,ite_eq_left hz] at h
  exact (TensorPlane.top z).mp (by omega)

theorem unique {W : Submodule F (F × F)} (hb : W ≠ ⊥) (ht : W ≠ ⊤)
    (i : Fin 3) {x y : F × F} (hd : x-y ∈ W) (hx : pair W x = 1)
    (hy : pair W y = 1) (ha : x ∈ axis F i) (hb' : y ∈ axis F i) : x = y := by
  by_contra hn
  have he := equal_line ht (proper F i) (sub_ne_zero.mpr hn) hd ((axis F i).sub_mem ha hb')
  subst W
  exact hn ((origin hb ht (singular F i) ha hx).trans
    (origin hb ht (singular F i) hb' hy).symm)

end CST2.ExposureLines
#print axioms CST2.ExposureLines.line_dim
#print axioms CST2.ExposureLines.scalar_cases
#print axioms CST2.ExposureLines.proper
#print axioms CST2.ExposureLines.singular
#print axioms CST2.ExposureLines.equal_line
#print axioms CST2.ExposureLines.cap
#print axioms CST2.ExposureLines.covered
#print axioms CST2.ExposureLines.origin
#print axioms CST2.ExposureLines.unique
