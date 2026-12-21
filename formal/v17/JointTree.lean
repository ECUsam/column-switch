import JointReplay

/-! Two typed finite replay trees at fixed stream rates. A hit returns
a previously known typed answer without a draw. The next miss may use
different answer types or distributions at each history. Empty answer
cells need no correspondence. The public trees and tape readers are
checked separately, with no matching of entire tapes. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.JointTree
open JointReplay OnlineCells OnlineLoss
set_option maxHeartbeats 3300000
set_option maxRecDepth 7600

inductive Tree (X R : Type) : Type 1
  | stop (r : R)
  | hit {A : Type} (old : A) (next : A → Tree X R)
  | miss {A : Type} [Fintype A] (read : X → A) (next : A → Tree X R)

variable {X Y₀ R A B : Type} {s : Finset X} {u : Finset Y₀}
  {f : X → R} {g : Y₀ → R} {p : Tree X R} {q : Tree Y₀ R}

def eval : Tree X R → X → R
  | .stop r, _ => r
  | .hit a next, w => eval (next a) w
  | @Tree.miss _ _ _ _ read next, w => eval (next (read w)) w

/-- Each tree is interpreted on its own tape. Only a visited stop
requires a check of that tape's reported record. -/
inductive Records (f : X → R) : Tree X R → Finset X → Prop
  | stop {s : Finset X} {r : R} (ok : ∀ w ∈ s, f w = r) : Records f (.stop r) s
  | hit {s : Finset X} {A : Type} {a : A} {next : A → Tree X R}
      (go : Records f (next a) s) : Records f (.hit a next) s
  | miss {s : Finset X} {A : Type} [Fintype A] {read : X → A} {next : A → Tree X R}
      (go : ∀ a, (child s read a).Nonempty → Records f (next a) (child s read a)) :
      Records f (.miss read next) s

theorem report (h : Records f p s) : ∀ w ∈ s, f w = eval p w := by
  induction h with
  | stop ok => exact fun w hw => by rw [eval]; exact ok w hw
  | hit _ ih => exact fun w hw => by rw [eval]; exact ih w hw
  | @miss s A inst read next _ ih =>
    intro w hw
    rw [eval]
    exact ih (read w) (PermCells.occupied hw read) w (PermCells.chosen hw read)

/-- Repeated edges can be contracted independently on the two sides.
At a miss, the local bijection is only on the answer alphabet. -/
inductive Paired : Tree X R → Tree Y₀ R → Finset X → Finset Y₀ → Prop
  | stop {s : Finset X} {u : Finset Y₀} (r : R) : Paired (.stop r) (.stop r) s u
  | hitL {s : Finset X} {u : Finset Y₀} {A : Type} {a : A}
      {next : A → Tree X R} {q : Tree Y₀ R}
      (go : Paired (next a) q s u) : Paired (.hit a next) q s u
  | hitR {s : Finset X} {u : Finset Y₀} {A : Type} {a : A}
      {next : A → Tree Y₀ R} {p : Tree X R}
      (go : Paired p (next a) s u) : Paired p (.hit a next) s u
  | miss {s : Finset X} {u : Finset Y₀} {A B : Type} [Fintype A] [Fintype B]
      {lx : X → A} {ry : Y₀ → B} {left : A → Tree X R} {right : B → Tree Y₀ R}
      (e : A ≃ B)
      (size : ∀ a, (child s lx a).card * u.card = (child u ry (e a)).card * s.card)
      (go : ∀ a, (child s lx a).Nonempty → (child u ry (e a)).Nonempty →
        Paired (left a) (right (e a)) (child s lx a) (child u ry (e a))) :
      Paired (.miss lx left) (.miss ry right) s u

theorem renamed (e : A ≃ B) (ry : Y₀ → B) (a : A) :
    child u (e.symm ∘ ry) a = child u ry (e a) := by
  ext w
  simp only [child,mem_filter,Function.comp_apply,Equiv.symm_apply_eq]

theorem replay (h : Paired p q s u) : Replay (eval p) (eval q) s u := by
  induction h with
  | stop r => exact .stop r (fun _ _ => by rw [eval]) (fun _ _ => by rw [eval])
  | hitL _ ih => exact transfer ih (fun _ _ => by rw [eval]) (fun _ _ => rfl)
  | hitR _ ih => exact transfer ih (fun _ _ => rfl) (fun _ _ => by rw [eval])
  | @miss s u A B ia ib lx ry left right e size _ ih =>
    refine .split lx (e.symm ∘ ry) ?_ ?_
    · intro a
      rw [renamed]
      exact size a
    · intro a hl hr
      rw [renamed] at hr ⊢
      refine transfer (ih a hl hr) ?_ ?_
      · intro w hw
        rw [eval,(portion hw).2]
      · intro w hw
        rw [eval,(portion hw).2]

theorem observed (h : Paired p q s u) (lf : Records f p s) (rg : Records g q u) :
    Replay f g s u :=
  transfer (replay h) (report lf) (report rg)

theorem compatible [Fintype A] [Fintype B] {lx : X → A} {ry : Y₀ → B}
    {left : A → Tree X R} {right : B → Tree Y₀ R}
    (e : A ≃ B) (k : Law A) (m : Law B)
    (same : ∀ a, k.mass a = m.mass (e a))
    (hl : splitLaw s lx k) (hr : splitLaw u ry m)
    (go : ∀ a, 0 < k.mass a →
      Paired (left a) (right (e a)) (child s lx a) (child u ry (e a))) :
    Paired (.miss lx left) (.miss ry right) s u := by
  refine .miss e ?_ (fun a h _ => go a (PermCells.positive hl h))
  intro a
  have equal : ((child s lx a).card : ℚ) * u.card =
      ((child u ry (e a)).card : ℚ) * s.card := by
    rw [hl,hr,same]
    ring
  exact_mod_cast equal

open ConcreteTrace WorkNumbers FramedKey PermPath LedgerView CheckedLog RawProfile
open StreamFramed FramedProfile FramedLayout StreamGroup
variable {J S B₀ H P U : Type} [DecidableEq J] {Y T : J → Type}
    {t : ℕ} {r : Profile} {M : FreshOrder.Machine Y H} {s₀ : H} {D : GatePath.Codec P Y}
    [Fintype J] [∀ j, Fintype (T j)]
    (L : Ledger M s₀ D r t S B₀) {c : Experiment S B₀ U} (law : Sampled L.l t c)
    (group : Address L.l t → J) (read : ∀ j, Y j ≃ (Cell group j → PadKey.Block) × T j)

theorem joint (Z : Type) [Fintype Z]
    (size : Fintype.card (∀ j, T j) = Fintype.card (Spare L.l t law.n) * Fintype.card Z)
    (trees : ∀ v, ∃ l r, Records (ledgerAt L group read v) l univ ∧
      Records (sampleAt L law v) r univ ∧ Paired l r univ univ) :
    KeyRefine.Joint L law group read Z := by
  apply JointReplay.joint L law group read Z size
  intro v
  obtain ⟨l,r,hl,hr,h⟩ := trees v
  exact observed h hl hr

end CST2.JointTree
#print axioms CST2.JointTree.report
#print axioms CST2.JointTree.renamed
#print axioms CST2.JointTree.replay
#print axioms CST2.JointTree.observed
#print axioms CST2.JointTree.compatible
#print axioms CST2.JointTree.joint
