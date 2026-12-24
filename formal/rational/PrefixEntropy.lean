import JointCoordinates
import JointHistory

/-!
An independent seed for each distinct permutation entry. The sampler
also keeps unused random choices. Only one capacity row (or one unused
point) is read from that seed. Choices for disjoint rounds remain free.
-/
open Finset
open scoped Classical
noncomputable section
namespace RationalSwitch.Prefix
open Joint

theorem fibre_member {W D : Type} {x : W} {s : Finset W} {f : W → D} {d : D} :
    x ∈ fibre s f d ↔ x ∈ s ∧ f x = d := mem_filter

abbrev Rate := Fin (2^1344)
abbrev Cap := Fin (2^256)
abbrev Point := Rate × Cap
abbrev Tick := Fin (2^128)
abbrev Window (D : Type) := {v : Finset D // v.Nonempty}
abbrev Choices (D : Type) := ∀ v : Window D, ↥v.val
abbrev Seed := Rate × Choices Cap × Choices Point
abbrev Coins := Tick → Seed

variable {D Z W U : Type}

def lookup [Inhabited D] (g : Choices D) (v : Finset D) : D :=
  if h : v.Nonempty then (g ⟨v,h⟩).val else default

def lookupEquiv {v : Finset D} (h : v.Nonempty) :
    Choices D ≃ ↥v × (∀ w : {w : Window D // w ≠ ⟨v,h⟩}, ↥w.val.val) :=
  Equiv.piSplitAt (⟨v,h⟩ : Window D) (fun s => ↥s.val)

def draw (v : Finset Point) (blocked : Finset Cap) (g : Seed) : Point :=
  (g.1, lookup g.2.1 (row v blocked g.1))

def spare (v : Finset Point) (g : Seed) : Point := lookup g.2.2 v

/-- All coordinates at and beyond the next tick remain unrestricted.
The fixed part of a tape includes the shared coins. -/
def Free (view : W ≃ Z × Coins) (s : Finset W) (n : ℕ) : Prop :=
  ∀ w ∈ s, ∀ y, (view y).1 = (view w).1 →
    (∀ j : Tick, j.val < n → (view y).2 j = (view w).2 j) → y ∈ s

def tap (view : W ≃ Z × Coins) (j : Tick) (w : W) := (view w).2 j

theorem Free.next {view : W ≃ Z × Coins} {s : Finset W} {j : Tick}
    (h : Free view s j.val) (f : Seed → D) (z : D) :
    Free view (fibre s (fun w => f (tap view j w)) z) (j.val + 1) := by
  intro w hw y coin prev
  obtain ⟨prior, eq⟩ := mem_filter.mp hw
  refine mem_filter.mpr ⟨h w prior y coin (fun i hi => prev i (Nat.lt_succ_of_lt hi)), ?_⟩
  change f ((view y).2 j) = z
  rw [prev j (Nat.lt_succ_self _)]
  exact eq

theorem Free.split {view : W ≃ Z × Coins} {s : Finset W} {j : Tick}
    (h : Free view s j.val) (a : Finset D) (e : Seed ≃ ↥a × U) :
    Split s (fun w => (e (tap view j w)).1.val) a := by
  let cut := view.trans (Equiv.prodCongr (Equiv.refl _) (Equiv.piSplitAt j (fun _ => Seed)))
  let perm := ((cut.trans (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _)).trans
    (Equiv.prodCongr e (Equiv.refl _))
  let final := perm.trans (Equiv.prodAssoc _ _ _)
  refine Split.ofFresh s a final ?_
  intro w hw d
  let y := final.symm (d, (final w).2)
  have hy := congrArg (fun x => x.2.2) (final.apply_symm_apply (d, (final w).2))
  change ((fun i : {i : Tick // i ≠ j} => (view y).2 i.val), (view y).1) =
    ((fun i : {i : Tick // i ≠ j} => (view w).2 i.val), (view w).1) at hy
  exact h w hw y (Prod.mk.inj hy).2 (fun i hi =>
    congrFun (Prod.mk.inj hy).1 ⟨i, Fin.ne_of_val_ne (ne_of_lt hi)⟩)

theorem Free.spareSplit {view : W ≃ Z × Coins} {s : Finset W} {j : Tick}
    (h : Free view s j.val) {v : Finset Point} (hv : v.Nonempty) :
    Split s (fun w => spare v (tap view j w)) v := by
  let e := (((Equiv.prodAssoc Rate (Choices Cap) (Choices Point)).symm.trans
    (Equiv.prodComm _ _)).trans (Equiv.prodCongr (lookupEquiv hv) (Equiv.refl _))).trans
      (Equiv.prodAssoc _ _ _)
  simp only [spare, lookup, dite_eq_left hv]
  exact h.split v e

set_option maxRecDepth 5000 in
theorem Free.rowSplit {view : W ≃ Z × Coins} {s : Finset W} {j : Tick}
    (h : Free view s j.val) {v : Finset Point} {b : Finset Cap}
    (filled : ∀ r, (row v b r).Nonempty) :
    RowSplit s (fun w => draw v b (tap view j w)) v b := by
  refine ⟨h.split univ (Equiv.prodCongr Split.all (Equiv.refl _)), ?_⟩
  intro r
  let e := (((Equiv.prodComm Rate (Choices Cap × Choices Point)).trans
    (Equiv.prodAssoc _ _ _)).trans (Equiv.prodCongr (lookupEquiv (filled r)) (Equiv.refl _))).trans
      (Equiv.prodAssoc _ _ _)
  let cut := view.trans (Equiv.prodCongr (Equiv.refl _) (Equiv.piSplitAt j (fun _ => Seed)))
  let perm := ((cut.trans (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _)).trans
    (Equiv.prodCongr e (Equiv.refl _))
  let final := perm.trans (Equiv.prodAssoc _ _ _)
  let a := fun w => (tap view j w).1
  have reduced : Split (fibre s a r) (fun w => (final w).1.val) (row v b r) := by
    refine Split.ofFresh (fibre s a r) _ final ?_
    intro w hw d
    obtain ⟨prior,eq⟩ := fibre_member.mp hw
    let y := final.symm (d, (final w).2)
    have hy := congrArg (fun x => x.2.2) (final.apply_symm_apply (d, (final w).2))
    change ((fun i : {i : Tick // i ≠ j} => (view y).2 i.val), (view y).1) =
      ((fun i : {i : Tick // i ≠ j} => (view w).2 i.val), (view w).1) at hy
    have ha : a y = a w := congrArg (fun x => x.2.1.2.2)
      (final.apply_symm_apply (d, (final w).2))
    exact fibre_member.mpr ⟨h w prior y (Prod.mk.inj hy).2 (fun i hi =>
      congrFun (Prod.mk.inj hy).1 ⟨i, Fin.ne_of_val_ne (ne_of_lt hi)⟩), ha.trans eq⟩
  obtain ⟨T, iso, hi⟩ := reduced
  refine ⟨T, iso, ?_⟩
  intro w
  have eq : (tap view j w.val).1 = r := (fibre_member.mp w.property).2
  simp only [draw]
  rw [eq, lookup, dite_eq_left (filled r)]
  exact hi w

end RationalSwitch.Prefix
