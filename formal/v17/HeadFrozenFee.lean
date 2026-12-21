import HeadFrozenRoot
import HeadFees

/-! Standalone anchor estimate for a fixed complete frozen table.
The partial transcript supplies the dimensions and profile parameters
only. The test ranges over a fresh uniform anchor. This estimate does
not add a second test to the same key or assert a conditional law. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.HeadFrozenFee
open Tensor Head PathOpening ProductAverage WorkNumbers
set_option maxHeartbeats 3700000
set_option maxRecDepth 9900

variable {F L C : Type} [Field F] [Field L] [Algebra F L]
    [Fintype F] [Fintype L] [Fintype C] {a b : ℕ}

theorem fixed {I : Type} [Fintype I] (o : Transcript F L C a b)
    (p : Profile) (fit : HeadFees.Fits o p)
    (D : I → Word Bool b → F) (Y : I → Word Bool a → F)
    (hl : ListBound F D o.T o.L) (hq : o.L < Fintype.card F)
    (hn : Fintype.card I ≤ o.n) :
    prob (fun z => ¬Valid L D Y o.T o.m z) ≤ anc p := by
  obtain ⟨hc,hm,hu,_,hanc,_⟩ := HeadFees.bounds o p fit
  apply le_trans _ hanc
  rw [HeadFees.mass _ (univ.filter fun z => ¬Valid L D Y o.T o.m z) (by intro z; simp)]
  apply HeadFees.ratio hu (Fintype.card_pos_iff.mpr ⟨o.z⟩)
  have h₀ := lemma42 L hl hq hn hc hm Y
  dsimp only at h₀
  rw [Nat.choose_two_right] at h₀
  rw [Nat.mul_assoc ((_ - _) ^ 3)]
  refine le_trans h₀ ?_
  have ha := fit.total
  have hb := fit.columns
  gcongr

open HeadFrozen
variable {S B : Type} [DecidableEq S] {M T : ℕ}
    (s : Source S B F a M) {G : Fin 65536 → Fin 16384 → F}
    (r : HeadRead.Input F L C a b G T)

theorem anchor (p : Profile) (fit : HeadFees.Fits (HeadRead.read r) p)
    (hl : CodeProject.scalarList G T 2530) (hq : 2530 < Fintype.card F) :
    prob (fun z => ¬Valid L (HeadRead.selected G r.width (addr s)) (Y s) T (7*2^53) z) ≤
      anc p := by
  refine fixed (HeadRead.read r) p fit (HeadRead.selected G r.width (addr s)) (Y s) ?_ hq ?_
  · exact CodeHead.visible (CodeBridge.list_bound hl) (addr s) (HeadRead.project F r.width)
      (HeadRead.onto F r.width) (fun _ => rfl)
  · have h := Fintype.card_le_of_injective (addr s) (addr s).injective
    rw [Fintype.card_fin 65536] at h
    exact h

end CST2.HeadFrozenFee
#print axioms CST2.HeadFrozenFee.fixed
#print axioms CST2.HeadFrozenFee.anchor
