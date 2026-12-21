import KeyRefine

/-! Conditional replay on finite tapes. A node compares the relative
sizes of its branches, not their absolute numbers of realizations. The
next alphabet and answer functions can depend on the entire path.
Leaves record the same terminal value on both occupied cells. No
global matching of samples or equality of terminal laws is assumed. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.JointReplay
open OnlineCells OnlineLoss
set_option maxHeartbeats 2600000
set_option maxRecDepth 7600

variable {X Y₀ R A : Type} {l : X → A} {q : Y₀ → A}
  {s : Finset X} {u : Finset Y₀} {d : ℕ}

/-- Integer form of equality in conditional distribution. -/
def Balanced (s : Finset X) (u : Finset Y₀) (l : X → A) (q : Y₀ → A) :=
  ∀ a, (child s l a).card * u.card = (child u q a).card * s.card

theorem shared [Fintype A] {k : Law A}
    (hl : splitLaw s l k) (hq : splitLaw u q k) : Balanced s u l q := by
  intro a
  have h : ((child s l a).card : ℚ) * u.card = ((child u q a).card : ℚ) * s.card := by
    rw [hl,hq]
    ring
  exact_mod_cast h

theorem scale (h : Balanced s u l q) (r : s.card = u.card * d) (a : A) :
    (child s l a).card = (child u q a).card * d := by
  by_cases hn : 0 < u.card
  · apply Nat.eq_of_mul_eq_mul_right hn
    rw [h,r]
    ring
  · have hu : u.card = 0 := Nat.eq_zero_of_not_pos hn
    have hs : s.card = 0 := by rw [r,hu,zero_mul]
    have h₁ : (child s l a).card ≤ s.card := card_filter_le _ _
    have h₂ : (child u q a).card ≤ u.card := card_filter_le _ _
    rw [Nat.eq_zero_of_le_zero (h₁.trans_eq hs),Nat.eq_zero_of_le_zero (h₂.trans_eq hu),
      zero_mul]

/-- The two observation functions have no relation away from the
current cells. The empty case never requires a continuation. -/
inductive Replay (f : X → R) (g : Y₀ → R) : Finset X → Finset Y₀ → Prop
  | stop {s : Finset X} {u : Finset Y₀} (r : R)
      (left : ∀ x ∈ s, f x = r) (right : ∀ y ∈ u, g y = r) : Replay f g s u
  | split {s : Finset X} {u : Finset Y₀} {A : Type} [Fintype A]
      (l : X → A) (q : Y₀ → A) (balance : Balanced s u l q)
      (branches : ∀ a, (child s l a).Nonempty → (child u q a).Nonempty →
        Replay f g (child s l a) (child u q a)) : Replay f g s u

variable {f : X → R} {g : Y₀ → R}

theorem portion {x : X} {a : A} (h : x ∈ child s l a) : x ∈ s ∧ l x = a :=
  mem_filter.mp h

theorem transfer {f' : X → R} {g' : Y₀ → R} (h : Replay f g s u)
    (lf : ∀ x ∈ s, f' x = f x) (rg : ∀ y ∈ u, g' y = g y) :
    Replay f' g' s u := by
  induction h with
  | stop r left right =>
    exact .stop r (fun x hx => (lf x hx).trans (left x hx))
      (fun y hy => (rg y hy).trans (right y hy))
  | split l q h _ ih =>
    exact .split l q h fun a ha hb => ih a ha hb
      (fun x hx => lf x (portion hx).1) (fun y hy => rg y (portion hy).1)

theorem same_law [Fintype A] {k : Law A}
    (hl : splitLaw s l k) (hq : splitLaw u q k)
    (go : ∀ a, 0 < k.mass a → Replay f g (child s l a) (child u q a)) :
    Replay f g s u :=
  .split l q (shared hl hq) (fun a h _ => go a (PermCells.positive hl h))

theorem constant {r : R} (h : ∀ x ∈ s, f x = r) (b : R) :
    (child s f b).card = if r = b then s.card else 0 := by
  by_cases eq : r = b
  · rw [ite_eq_left eq,child,filter_true_of_mem (fun x hx => (h x hx).trans eq)]
  · have he : child s f b = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
      eq ((h x (portion hx).1).symm.trans (portion hx).2)
    rw [he,card_empty,ite_eq_right eq]

theorem partition [Fintype A] (s : Finset X) (l : X → A) (f : X → R) (b : R) :
    (child s f b).card = ∑ a, (child (child s l a) f b).card := by
  simp only [child,card_filter,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp

theorem counts (h : Replay f g s u) (size : s.card = u.card * d) (b : R) :
    (child s f b).card = (child u g b).card * d := by
  induction h with
  | stop r left right =>
    rw [constant left,constant right,size]
    split <;> simp
  | @split s u A inst l q balance _ ih =>
    rw [partition s l,partition u q,sum_mul]
    apply sum_congr rfl
    intro a _
    have hs := scale balance size a
    by_cases hl : (child s l a).Nonempty
    · have hr : (child u q a).Nonempty := by
        by_contra he
        rw [not_nonempty_iff_eq_empty.mp he,card_empty,zero_mul] at hs
        exact (card_pos.mpr hl).ne' hs
      exact ih a hl hr hs
    · have e : child s l a = ∅ := not_nonempty_iff_eq_empty.mp hl
      rw [e,child,filter_empty,card_empty]
      symm
      apply Nat.eq_zero_of_le_zero
      exact (Nat.mul_le_mul_right d (card_filter_le _ _)).trans_eq
        (hs.symm.trans (by rw [e,card_empty]))

theorem all [Fintype X] [Fintype Y₀] (h : Replay f g univ univ)
    (size : Fintype.card X = Fintype.card Y₀ * d) (b : R) :
    Fintype.card {x // f x = b} = Fintype.card {y // g y = b} * d := by
  have e := counts h (d:=d) (by simpa using size) b
  simpa only [Fintype.card_subtype,child] using e

open ConcreteTrace WorkNumbers FramedKey PermPath LedgerView CheckedLog RawProfile
open StreamFramed FramedProfile FramedLayout StreamGroup
variable {J S B H P U Z : Type} [DecidableEq J] {Y T : J → Type}
    {t : ℕ} {r : Profile} {M : FreshOrder.Machine Y H} {s₀ : H} {D : GatePath.Codec P Y}
    [∀ j, Fintype (Y j)] [Fintype J] [∀ j, Fintype (T j)]
    (L : Ledger M s₀ D r t S B) {c : Experiment S B U} (law : Sampled L.l t c)
    (group : Address L.l t → J) (read : ∀ j, Y j ≃ (Cell group j → PadKey.Block) × T j)

def ledgerAt (v : Address L.l t → PadKey.Block) (x : ∀ j, T j) :=
  logRows L ((StreamGroup.pack group read).symm (v,x))

def sampleAt (v : Address L.l t → PadKey.Block) (y : Spare L.l t law.n) :=
  sampleRows L law (StreamGlobal.factor.symm (v,y))

omit [∀ j, Fintype (Y j)] in
theorem joint (Z : Type) [Fintype Z]
    (size : Fintype.card (∀ j, T j) = Fintype.card (Spare L.l t law.n) * Fintype.card Z)
    (couple : ∀ v, Replay (ledgerAt L group read v) (sampleAt L law v) univ univ) :
    KeyRefine.Joint L law group read Z :=
  fun v => all (couple v) size

theorem layout (Z : Type) [Fintype Z]
    (size : Fintype.card (∀ j, T j) = Fintype.card (Spare L.l t law.n) * Fintype.card Z)
    (couple : ∀ v, Replay (ledgerAt L group read v) (sampleAt L law v) univ univ) :
    ∃ ctx : executions Y → U, ∃ view : Layout L ctx law,
      KeyRefine.Matches L law group read ctx view :=
  KeyRefine.refineKeys L law group read (joint L law group read Z size couple)

end CST2.JointReplay
#print axioms CST2.JointReplay.shared
#print axioms CST2.JointReplay.scale
#print axioms CST2.JointReplay.portion
#print axioms CST2.JointReplay.transfer
#print axioms CST2.JointReplay.constant
#print axioms CST2.JointReplay.partition
#print axioms CST2.JointReplay.counts
#print axioms CST2.JointReplay.all
#print axioms CST2.JointReplay.joint
#print axioms CST2.JointReplay.layout
#print axioms CST2.JointReplay.same_law
