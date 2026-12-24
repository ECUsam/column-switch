import PrefixTree

/-!
Eliminate the abstract replay hypothesis for policies interacting
adaptively with a full public permutation. The remaining interface
identifies the two coordinate systems and the two deterministic
interpreters. It carries no coupling or probability inequalities.
-/
open Finset
open scoped Classical
noncomputable section
namespace RationalSwitch.Prefix
open Joint Compose

variable {I Ω O C X M : Type} {A : I → Type}

/-- `shared` can include a whole random compression function as well as
strategy coins, since they are independent of the true permutation. The
public policy can expose any number of their values between calls.
The simulator view includes the unobserved parts of each random seed.
`record` identifies the first-use permutation addresses on each path. -/
structure Instance (s : Simulation A O C X M) (real : Ω → Receipt O C X M) where
  shared : Type
  finite : Fintype shared
  trueView : Ω ≃ World × shared
  simView : Tape A ≃ shared × Coins
  policy : shared → Policy I (Receipt O C X M)
  trueRun : ∀ x, real x = actual (trueView x).1 (policy (trueView x).2)
  simRun : ∀ w, Finish s w (simulate (simView w).2 [] (policy (simView w).1)).1
  record : ∀ w, Fits (s.log w) 0 (simulate (simView w).2 [] (policy (simView w).1)).2

variable {s : Simulation A O C X M} {real : Ω → Receipt O C X M}

theorem firstSplit {D U V : Type} [Fintype D] [Fintype U] (e : U ≃ D × V) :
    Split univ (fun a => (e a).1) univ :=
  Split.ofFresh univ univ (e.trans (Equiv.prodCongr Split.all (Equiv.refl _)))
    (fun _ _ _ => mem_univ _)

variable [DecidableEq I] [Fintype I] [∀ i, Fintype (A i)] [Fintype Ω]

theorem Instance.replay (p : Instance s real) {t : ℚ}
    (valid : ∀ w, (s.log w).Valid t) (hi : t ≤ 2^128) :
    Joint.Replay s real t univ univ ∅ := by
  let _ := p.finite
  let ta := fun x => (p.trueView x).2
  let sa := fun w => (p.simView w).1
  refine Replay.common ta sa (firstSplit (p.trueView.trans (Equiv.prodComm _ _)))
    (firstSplit p.simView) ?_
  intro z hl hu
  refine replayAt (trueView := p.trueView) (simView := p.simView)
    (g := []) (z := z) valid hi (p.policy z) ?_ ?_ ?_ List.nodup_nil hl hu ?_
  · constructor
    · intro a ha
      have h : (p.trueView a).2 = z := (fibre_member.mp ha).2
      rw [p.trueRun, h]
    · intro w hw
      have h : (p.simView w).1 = z := (fibre_member.mp hw).2
      rw [← h]
      exact ⟨p.simRun w, p.record w⟩
  · intro a
    simp only [fibre_member, ta, mem_univ, true_and,List.not_mem_nil,
      false_implies, implies_true, and_true]
  · intro w hw y he _
    exact fibre_member.mpr ⟨mem_univ _, he.trans (fibre_member.mp hw).2⟩
  · intro _ _ _ hx
    exact (notMem_empty _ hx).elim

end RationalSwitch.Prefix
