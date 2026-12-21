import ProfileLedger

/-! Per-key protocol tests before choosing a charged opening. The
switch test is a projection of the enabled event at its actual
prefix. A reader of words can stop after any successful prefix. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.PhaseRule
open StageFees WorkNumbers DrawLaw BatchLaw TapeFees FiveKeys Tensor Coordinates CST2.Bind Head
open PathOpening ProfileLedger
set_option maxHeartbeats 3300000
set_option maxRecDepth 7600

def cylinder {Z B E U : Type} [Fintype Z] [Fintype B] [Fintype E]
    (A : ℕ → Tape Z B E → Prop) (l s c : Tape Z B E → Prop)
    (f : ℕ → Tape Z B E → Prop) (u : Fin 5)
    (read : Tape Z B E → U) (w : Tape Z B E) (y : U) : Prop :=
  ∃ v, (hist _ _ _ u).r w v ∧ read v = y ∧ LiveCharge.enabled A l s c f v u

inductive Primitive (U : Type) (r : Profile) : (U → Prop) → ℚ → Prop where
  | dormant {q : ℚ} (h : 0 ≤ q) : Primitive U r (fun _ => False) q
  | anchor {F K C : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
      [Fintype C] {a b : ℕ} (o : Transcript F K C a b)
      (e : U ≃ (Word K a × Word K b)) (fit : HeadFees.Fits o r) (hl : setupOK o) :
      Primitive U r (fun y => ¬ Valid K o.D o.Y o.T o.m (e y)) (beta r)
  | projection {F K C : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
      [Fintype C] {a b : ℕ} (o : Transcript F K C a b)
      (e : U ≃ Draw K C a) (fit : HeadFees.Fits o r) (hl : setupOK o)
      (hz : Valid K o.D o.Y o.T o.m o.z) (hq : o.q o.star = query F (chi b o.z.2) o.val) :
      Primitive U r (fun y => e y ∈ sampleFailures o.D o.Y o.T o.q₀ o.q) (beta r)
  | last {E V : Type} [Field E] {n s T : ℕ} (a : ReverseBatch.State E V n) (v : V)
      (e : U ≃ (Fin s → Fin n)) (hn : n = r.last.n) (hs : s = r.last.s) (ht : T = r.last.T) :
      Primitive U r (fun y => ReverseEnd.miss a T v (e y)) (sampling r.last)
  | batch {E V : Type} [Field E] [Fintype E] {n s : ℕ}
      (a : ReverseBatch.State E V n) (v : V) (d : Fin s → Fin n)
      (e : U ≃ (Fin s → E)) (hq : Fintype.card E = q r ^ 3) :
      Primitive U r (fun y => ReverseEnd.cancel a v d (e y)) (beta r)
  | quadratic {E : Type} [Field E] [Fintype E] {k : ℕ} (v w : HonestRun.Vec E (k+1))
      (g : Polynomial E) (e : U ≃ E) (hq : Fintype.card E = q r ^ 3)
      (hg : g.natDegree ≤ 2) :
      Primitive U r (fun y => HonestEnd.accident v w g (e y)) (beta r)
  | turn {E V I : Type} [Field E] [Fintype E] [Fintype I] [AddCommGroup V] [Module E V]
      {m R n s T : ℕ} (e : (Fin m → E) ≃ₗ[E] ReplyModel.Pair E V)
      (S : Finset (V × V)) (d : Data E (Fin R → E) I n s)
      (w : Tape (Fin R → E) (Batch E I n s) E)
      {read : Tape (Fin R → E) (Batch E I n s) E → U}
      {o a : Stage} (h : (o,a) ∈ adjacent r)
      (hQ : Fintype.card E = size r) (hm : m = o.k) (hR : R = StageFees.seeds r a)
      (hn : n = o.n) (ht : T = o.T) (hs : s = o.s) (hL : S.card ≤ a.L)
      (u : Fin 5) (pos : Read (Fin R → E) (Batch E I n s) E U u read)
      (rules₁ : Batch E I n s → FoldDraws.Rule (Fin R → E) E
        (FoldRule.charge r.packed (Fintype.card E) a.k R a.L 1))
      (rules₂ : Batch E I n s × E → FoldDraws.Rule (Fin R → E) E
        (FoldRule.charge r.packed (Fintype.card E) a.k R a.L 2))
      (rules₃ : Batch E I n s × E × E → FoldDraws.Rule (Fin R → E) E
        (FoldRule.charge r.packed (Fintype.card E) a.k R a.L 3)) :
      Primitive U r (let b := FoldRule.charge r.packed (Fintype.card E) a.k R a.L
        cylinder (FoldDraws.events b rules₁ rules₂ rules₃)
        (lock e S) (sample d T) (cancel d) (FoldDraws.fold b rules₁ rules₂ rules₃) u read w)
        (if u.val = 1 then eta r o else beta r)

def prefixTest {W Z : Type} [Fintype W] [Fintype Z] {n : ℕ} (p : LimbProduct.Schedule W Z)
    (f : Z → Prop) (w : Fin n → W) : Prop :=
  ∃ j, ∃ hj : j ≤ n, ∃ z, LimbSampling.run j (LimbProduct.program p)
    (LimbCutoff.take hj w) = some z ∧ f z

inductive Rule (U : Type) (r : Profile) : (U → Prop) → ℚ → Prop where
  | raw {f c} (h : Primitive U r f c) : Rule U r f c
  | words {W Z : Type} [Fintype W] [Nonempty W] [Fintype Z] {n : ℕ}
      (e : U ≃ (Fin n → W)) (p : LimbProduct.Schedule W Z)
      (base : Z) {f c} (h : Primitive Z r f c) : Rule U r (prefixTest p f ∘ e) c

variable {J : Type} [DecidableEq J] {Y : J → Type}
  {r : Profile} {c : ℚ} {k : J} {w : ∀ j, Y j} {event : (∀ j, Y j) → Prop} {f : Y k → Prop}

theorem derive (h : Primitive (Y k) r f c)
    (hit : ∀ y, event (Function.update w k y) → f y) :
    SlotProof.Case k w event r c := by
  cases h with
  | dormant hp => exact .empty hp hit
  | anchor o e h hl => exact .anchor o e h hl hit
  | projection o e h hl hz hq => exact .projection o e h hl hz hq hit
  | last a v e hn hs ht => exact .last a v e hn hs ht hit
  | batch a v d e hq => exact .batch a v d e hq hit
  | quadratic v w g e hq hg => exact .quadratic v w g e hq hg hit
  | turn e S d w h hQ hm hR hn ht hs hL u pos r₁ r₂ r₃ =>
    exact .turn e S d w h hQ hm hR hn ht hs hL u pos r₁ r₂ r₃ hit

theorem readAt (h : Rule (Y k) r f c)
    (hit : ∀ y, event (Function.update w k y) → f y) :
    ReadAt k w event r c := by
  cases h with
  | raw h => exact .decoded (derive h hit)
  | words e p base h =>
    refine .words e p base _ ?_ hit
    exact derive h (fun y hy => by simpa using hy)

end CST2.PhaseRule
#print axioms CST2.PhaseRule.derive
#print axioms CST2.PhaseRule.readAt
