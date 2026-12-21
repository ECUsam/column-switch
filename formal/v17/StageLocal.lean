import SwitchApply
import StageFees

/-! The ledger price for the fresh coordinate of an actual adjacent
table pair. The only local payment argument is prefix consistency as
the new coordinate varies. The powers, cutoffs and prices are computed
from the selected Table 4 profile. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.StageLocal
open StageFees WorkNumbers DrawLaw BatchLaw TapeFees FiveKeys
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

variable {r : Profile} {o a : Stage}

theorem parameters (hr : r ∈ profiles) (h : (o,a) ∈ adjacent r)
    {E : Type} [Fintype E] (hq : Fintype.card E = size r) :
    (⟨r.packed,Fintype.card E,a.n,rank r a,a.T,a.L,StageFees.seeds r a,a.k⟩ :
      CertCheck.Profile) ∈ CertCheck.profiles ∧ o.k = 8*a.k ∧
      rank r a < a.T ∧ a.T ≤ a.n ∧ (StageFees.seeds r a = 27 ∨ StageFees.seeds r a = 34) := by
  obtain ⟨hs,hm,_,_,hz,ht,hR,_⟩ := verified hr h
  rw [hq]
  exact ⟨hs,hm,hz,ht,hR⟩

variable {E V I J : Type} [Field E] [Fintype E] [Fintype I]
  [AddCommGroup V] [Module E V] [DecidableEq J] {Y : J → Type} [∀ j, Fintype (Y j)]
  (key : J) (x : ∀ j, Y j) (event : (∀ j, Y j) → Prop)
  {m R n s T : ℕ} (e : (Fin m → E) ≃ₗ[E] ReplyModel.Pair E V)
  (S : Finset (V × V)) (d : Data E (Fin R → E) I n s)
  (w : Tape (Fin R → E) (Batch E I n s) E)
  {read : Tape (Fin R → E) (Batch E I n s) E → Y key}

theorem collect (hr : r ∈ profiles) (h : (o,a) ∈ adjacent r)
    (hQ : Fintype.card E = size r) (hm : m = o.k) (hR : R = StageFees.seeds r a)
    (hn : n = o.n) (ht : T = o.T) (hs : s = o.s) (hL : S.card ≤ a.L)
    (u : Fin 5) (pos : Read (Fin R → E) (Batch E I n s) E (Y key) u read)
    (rules₁ : Batch E I n s → FoldDraws.Rule (Fin R → E) E
      (FoldRule.charge r.packed (Fintype.card E) a.k R a.L 1))
    (rules₂ : Batch E I n s × E → FoldDraws.Rule (Fin R → E) E
      (FoldRule.charge r.packed (Fintype.card E) a.k R a.L 2))
    (rules₃ : Batch E I n s × E × E → FoldDraws.Rule (Fin R → E) E
      (FoldRule.charge r.packed (Fintype.card E) a.k R a.L 3))
    (prefixEq : ∀ y, event (Function.update x key y) →
      let b := FoldRule.charge r.packed (Fintype.card E) a.k R a.L
      ∃ v, (hist _ _ _ u).r w v ∧ read v = y ∧
        LiveCharge.enabled (FoldDraws.events b rules₁ rules₂ rules₃)
         (lock e S) (sample d T) (cancel d) (FoldDraws.fold b rules₁ rules₂ rules₃) v u) :
    FreshLedger.paid event (if u.val = 1 then eta r o else beta r) key x := by
  obtain ⟨_,_,_,hn',_,_,hR',hη,_⟩ := verified hr h
  let _ : NeZero n := ⟨by omega⟩
  refine SwitchApply.local_fee e S d T w key x event pos hL (by omega) _ ?_
    (FoldRule.charge r.packed (Fintype.card E) a.k R a.L) rules₁ rules₂ rules₃ ?_ prefixEq
  · split
    · exact hη
    · exact (WorkNumbers.certificate hr).2.2.2.1
  · rw [StageFees.original hm hQ hR hn ht hs rfl rfl]
    exact StageFees.paid hr h u (Nat.le_of_lt_succ u.isLt)

end CST2.StageLocal
#print axioms CST2.StageLocal.parameters
#print axioms CST2.StageLocal.collect
