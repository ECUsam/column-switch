import StageLocal
import SharedHead
import GateAssemble

/-! A local explanation for the first charged position at one fixed
private completion. Cases use the actual head, five switch and terminal
tests. No constructor accepts an arbitrary Fee or an estimated mass. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.SlotProof
open StageFees WorkNumbers DrawLaw BatchLaw TapeFees FiveKeys Tensor Coordinates CST2.Bind Head
open PathOpening
set_option maxHeartbeats 3300000
set_option maxRecDepth 7000

variable {J : Type} [DecidableEq J] {Y : J → Type} [∀ j, Fintype (Y j)]
  (key : J) (x : ∀ j, Y j) (event : (∀ j, Y j) → Prop) (r : Profile)

inductive Case (key : J) (x : ∀ j, Y j) (event : (∀ j, Y j) → Prop) (r : Profile) :
    ℚ → Prop where
  | empty {price : ℚ} (pos : 0 ≤ price)
      (no : ∀ y, ¬event (Function.update x key y)) : Case key x event r price
  | anchor {F K C : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
      [Fintype C] {a b : ℕ} (o : Transcript F K C a b)
      (e : Y key ≃ (Word K a × Word K b)) (fit : HeadFees.Fits o r) (hl : setupOK o)
      (hit : ∀ y, event (Function.update x key y) → ¬ Valid K o.D o.Y o.T o.m (e y)) :
      Case key x event r (beta r)
  | projection {F K C : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
      [Fintype C] {a b : ℕ} (o : Transcript F K C a b)
      (e : Y key ≃ Draw K C a) (fit : HeadFees.Fits o r) (hl : setupOK o)
      (hz : Valid K o.D o.Y o.T o.m o.z) (hq : o.q o.star = query F (chi b o.z.2) o.val)
      (hit : ∀ y, event (Function.update x key y) → e y ∈ sampleFailures o.D o.Y o.T o.q₀ o.q) :
      Case key x event r (beta r)
  | last {E U : Type} [Field E] {n s T : ℕ} (a : ReverseBatch.State E U n) (v : U)
      (e : Y key ≃ (Fin s → Fin n)) (hn : n = r.last.n) (hs : s = r.last.s) (ht : T = r.last.T)
      (hit : ∀ y, event (Function.update x key y) → ReverseEnd.miss a T v (e y)) :
      Case key x event r (sampling r.last)
  | batch {E U : Type} [Field E] [Fintype E] {n s : ℕ}
      (a : ReverseBatch.State E U n) (v : U) (d : Fin s → Fin n)
      (e : Y key ≃ (Fin s → E)) (hq : Fintype.card E = q r ^ 3)
      (hit : ∀ y, event (Function.update x key y) → ReverseEnd.cancel a v d (e y)) :
      Case key x event r (beta r)
  | quadratic {E : Type} [Field E] [Fintype E] {k : ℕ} (v w : HonestRun.Vec E (k+1))
      (g : Polynomial E) (e : Y key ≃ E) (hq : Fintype.card E = q r ^ 3)
      (hg : g.natDegree ≤ 2)
      (hit : ∀ y, event (Function.update x key y) → HonestEnd.accident v w g (e y)) :
      Case key x event r (beta r)
  | turn {E V I : Type} [Field E] [Fintype E] [Fintype I] [AddCommGroup V] [Module E V]
      {m R n s T : ℕ} (e : (Fin m → E) ≃ₗ[E] ReplyModel.Pair E V)
      (S : Finset (V × V)) (d : Data E (Fin R → E) I n s)
      (w : Tape (Fin R → E) (Batch E I n s) E)
      {read : Tape (Fin R → E) (Batch E I n s) E → Y key}
      {o a : Stage} (h : (o,a) ∈ adjacent r)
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
      Case key x event r (if u.val = 1 then eta r o else beta r)

theorem paid (hr : r ∈ profiles) {price : ℚ} (h : Case key x event r price) :
    FreshLedger.paid event price key x := by
  cases h with
  | empty pos no =>
    refine ⟨⟨fun _ => False,0,?_⟩,pos,fun y h => no y h⟩
    simp [ProductAverage.prob]
  | anchor o e fit hl hit =>
    obtain ⟨_,_,_,_,_,_,hp,_⟩ := HeadFees.bounds o r fit
    exact EndFees.pay event key x e (HeadFees.anchor o r fit hl) hp hit
  | projection o e fit hl hz hq hit =>
    obtain ⟨_,_,_,_,_,_,_,hp⟩ := HeadFees.bounds o r fit
    exact EndFees.pay event key x e (HeadFees.projection o r fit hl hz hq) hp hit
  | last a v e hn hs ht hit =>
    exact EndFees.pay event key x e (EndFees.sample a v hr hn hs ht) le_rfl hit
  | @batch E _ _ _ _ _ a v d e hq hit =>
    refine EndFees.pay event key x e (EndFees.cancel a v d) ?_ hit
    change 1 / (Fintype.card E:ℚ) ≤ beta r
    rw [hq]
    exact (EndFees.prices hr).2.2.2.2.1
  | @quadratic E _ _ _ v w g e hq hg hit =>
    refine EndFees.pay event key x e (EndFees.quadratic v w g) ?_ (fun y hy => ⟨hg,hit y hy⟩)
    change 2 / (Fintype.card E:ℚ) ≤ beta r
    rw [hq]
    exact (EndFees.prices hr).2.2.2.2.2
  | turn e S d w h hQ hm hR hn ht hs hL u pos r₁ r₂ r₃ ctx =>
    exact StageLocal.collect key x event e S d w hr h hQ hm hR hn ht hs hL u pos r₁ r₂ r₃ ctx

end CST2.SlotProof
#print axioms CST2.SlotProof.paid
