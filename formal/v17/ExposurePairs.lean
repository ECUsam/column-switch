import ExposureRank
import ExposureLabels

/-! Appendix E.2. The triple witness labels are the actual arrays of
two differences. Each active slot stores a projective direction and a
length-b vector. Simultaneous scaling leaves every block rank unchanged. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.ExposurePairs
open ExposureLabels ExposureRank
set_option maxHeartbeats 3200000

variable {F R Ω : Type} [Field F] {b M : ℕ}

def slots (x : Fin b → F × F) : Bool → Option (Atom F b) :=
  Classical.choose (compress x)

theorem weight (x : Fin b → F × F) :
    (∑ i, if slots x i ≠ none then 1 else 0 : ℕ) = rank x :=
  (Classical.choose_spec (compress x)).1

theorem decode_slots (x : Fin b → F × F) (j : Fin b) :
    decode (slots x false) j + decode (slots x true) j = x j :=
  (Classical.choose_spec (compress x)).2 j

variable [Fintype R]

abbrev Pair (R F : Type) [Fintype R] [Field F] (b M : ℕ) :=
  {x : R → Fin b → F × F // (∑ i, rank (x i)) = M}

def pairCode (x : Pair R F b M) : Sparse (R × Bool) (Atom F b) M :=
  ⟨fun ij => slots (x.val ij.1) ij.2,by
    rw [active,card_filter,Fintype.sum_prod_type]
    exact (sum_congr rfl fun i _ => weight (x.val i)).trans x.property⟩

theorem pair_inj : Function.Injective (pairCode (R:=R) (F:=F) (b:=b) (M:=M)) := by
  intro x y h
  apply Subtype.ext
  funext i j
  have he (u : Bool) : slots (x.val i) u = slots (y.val i) u :=
    congrFun (congrArg Subtype.val h) (i,u)
  rw [← decode_slots (x.val i),← decode_slots (y.val i),he,he]

theorem pair_count (R F : Type) [Fintype R] [Field F] [Fintype F] (b M : ℕ) :
    Fintype.card (Pair R F b M) ≤ (2 * Fintype.card R).choose M *
      ((Fintype.card F + 1) * Fintype.card F^b)^M := by
  let _ : Inhabited (Atom F b) := ⟨(none,0)⟩
  have hc : Fintype.card (Atom F b) ≤ (Fintype.card F + 1) * Fintype.card F^b := by
    rw [Fintype.card_prod,Fintype.card_option,Fintype.card_fun,Fintype.card_fin]
  have h := sparse_count (pairCode (R:=R) (M:=M)) pair_inj hc
  rwa [Fintype.card_prod,Fintype.card_bool,mul_comm (Fintype.card R)] at h

theorem dim_smul (x : R → Fin b → F × F) {c : F} (hc : c ≠ 0) :
    (∑ i, rank ((c • x) i)) = ∑ i, rank (x i) := by
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply,rank,rank,range_smul hc]

theorem pair_scale [Fintype F] (test : (R → Fin b → F × F) → Ω → Prop) (w : Ω)
    (found : ∃ x : Pair R F b M, x.val ≠ 0 ∧ test x.val w)
    (closed : ∀ x, test x w → ∀ c : F, c ≠ 0 → test (c • x) w) :
    Fintype.card F - 1 ≤
      (TensorWitness.witnesses (indexed (fun x : Pair R F b M => test x.val)) w).card := by
  refine scale F Subtype.val _ w found ?_
  intro x hx c hc
  exact ⟨⟨c • x.val,by rw [dim_smul x.val hc,x.property]⟩,rfl,closed _ hx c hc⟩

end CST2.ExposurePairs
#print axioms CST2.ExposurePairs.weight
#print axioms CST2.ExposurePairs.decode_slots
#print axioms CST2.ExposurePairs.pair_inj
#print axioms CST2.ExposurePairs.pair_count
#print axioms CST2.ExposurePairs.dim_smul
#print axioms CST2.ExposurePairs.pair_scale
