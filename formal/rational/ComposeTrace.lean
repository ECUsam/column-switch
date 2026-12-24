import Joint
import Mathlib.Tactic.Linarith

/-!
Deterministic extraction logic for a simulated verification log.
A profile supplies the two thresholds. The log exposes the *entire* first
and joint support sets, the exact head support, and two chains of reference
claims. The data types for openings, commitments, parents and messages
remain abstract. Instantiating the algebra and the verifier is separate.
-/
open Finset
open scoped Classical
noncomputable section
namespace RationalSwitch.Compose

variable {I O C X M : Type}

/-- One experiment can have arbitrarily many openings of the same commitment.
The extracted parent is the computed value for an accepted opening. -/
structure Transcript (O C X M : Type) where
  accepted : O → Prop
  root : O → C
  candidate : C → X → Prop
  extracted : O → X
  unpack : X → M
  explains : O → M → Prop

/-- The bad event includes inconsistent extractions across openings.
Commitments with no accepted opening impose no obligation. -/
def Transcript.Bad (p : Transcript O C X M) : Prop :=
  ¬ ∀ c, (∃ o, p.accepted o ∧ p.root o = c) →
    ∃ x, p.candidate c x ∧ (∀ y, p.candidate c y → y = x) ∧
      ∀ o, p.accepted o → p.root o = c →
        p.extracted o = x ∧ p.explains o (p.unpack x)

inductive Stage
  | anchor | projection | multiplier | head | tail | link
  | first (round : Fin 9)
  | last (round : Fin 5)

structure Trace (I O C X M : Type) extends Transcript O C X M where
  stop : I → Prop
  key : O → Stage → I
  tested : O → Stage → Prop
  anchorValid : O → Prop
  A : ℕ
  T : ℕ
  firstSupport : O → Finset ℕ
  jointSupport : O → Finset ℕ
  tailHits : O → Prop
  represented : O → Prop
  linked : O → Prop
  lastClaim : O → ℕ → Prop
  firstClaim : O → ℕ → Prop
  sampledEquation : O → Prop
  exactHead : O → Finset ℕ
  headHits : O → Prop
  target : O → Prop
  lifted : O → Prop
  contractions : O → Prop

namespace Trace
variable (p : Trace I O C X M)

/-- Local implications are tested on the appropriate full prefix.
An implication fails if a false parent becomes a true child, not the converse. -/
def failure (o : O) : Stage → Prop
  | .anchor => ¬ p.anchorValid o ∨ ¬ Set.Subsingleton {x | p.candidate (p.root o) x}
  | .projection => p.anchorValid o ∧ p.T ≤ (p.exactHead o).card ∧ p.target o ∧
      ¬ (p.lifted o ∧ p.contractions o)
  | .multiplier => p.A ≤ (p.firstSupport o).card ∧ ¬ p.represented o
  | .head => p.sampledEquation o ∧
      (¬ (p.target o ∧ p.headHits o) ∨ (p.headHits o ∧ (p.exactHead o).card < p.T))
  | .tail => p.tailHits o ∧ (p.jointSupport o).card < p.A
  | .link => p.represented o ∧ p.A ≤ (p.jointSupport o).card ∧ ¬ p.linked o
  | .first i => p.firstClaim o (i.val + 1) ∧ ¬ p.firstClaim o i.val
  | .last i => p.lastClaim o (i.val + 1) ∧ ¬ p.lastClaim o i.val

/-- One union per full key, including all eligible continuations at that key. -/
def fault (i : I) : Prop :=
  ∃ o s, p.key o s = i ∧ p.tested o s ∧ p.failure o s

def stopped : Prop := ∃ i, p.stop i

/-- Exact checks and identities in the absence of a freezing stop. No
probabilistic implication is an input to this structure. -/
structure Checks : Prop where
  testedAll : ∀ o, p.accepted o → ∀ s, p.tested o s
  both : ∀ o, p.accepted o → p.jointSupport o ⊆ p.firstSupport o
  tail : ∀ o, p.accepted o → p.tailHits o
  terminal : ∀ o, p.accepted o → p.lastClaim o 5
  splice : ∀ o, p.accepted o → p.linked o → p.lastClaim o 0 → p.firstClaim o 9
  expand : ∀ o, p.accepted o → p.firstClaim o 0 → p.sampledEquation o
  anchors : ∀ o, p.accepted o → p.lifted o → p.contractions o →
    p.candidate (p.root o) (p.extracted o)
  evaluation : ∀ o, p.accepted o → p.contractions o →
    p.explains o (p.unpack (p.extracted o))

private theorem backwards {n : ℕ} {claim : ℕ → Prop} (terminal : claim n)
    (step : ∀ i : Fin n, ¬ (claim (i.val + 1) ∧ ¬ claim i.val)) : claim 0 := by
  induction n with
  | zero => exact terminal
  | succ n ih =>
    exact ih (by_contra fun h => step ⟨n, Nat.lt_succ_self n⟩ ⟨terminal, h⟩)
      (fun i => step (Fin.castSucc i))

theorem recover (v : p.Checks) (clean : ∀ i, ¬ p.fault i) (o : O) (ha : p.accepted o) :
    p.candidate (p.root o) (p.extracted o) ∧
    Set.Subsingleton {x | p.candidate (p.root o) x} ∧
    p.explains o (p.unpack (p.extracted o)) := by
  have ok (s : Stage) : ¬ p.failure o s := fun h =>
    clean (p.key o s) ⟨o, s, rfl, v.testedAll o ha s, h⟩
  have joint : p.A ≤ (p.jointSupport o).card :=
    le_of_not_gt fun h => ok .tail ⟨v.tail o ha, h⟩
  have large := joint.trans (card_le_card (v.both o ha))
  have rep : p.represented o := by_contra fun h => ok .multiplier ⟨large, h⟩
  have link : p.linked o := by_contra fun h => ok .link ⟨rep, joint, h⟩
  have last := backwards (v.terminal o ha) (fun i => ok (.last i))
  have first := backwards (v.splice o ha link last) (fun i => ok (.first i))
  have eqn := v.expand o ha first
  have good : p.target o ∧ p.headHits o := by_contra fun h => ok .head ⟨eqn, .inl h⟩
  have full : p.T ≤ (p.exactHead o).card :=
    le_of_not_gt fun h => ok .head ⟨eqn, .inr ⟨good.2, h⟩⟩
  have valid : p.anchorValid o := by_contra fun h => ok .anchor (.inl h)
  have unique : Set.Subsingleton {x | p.candidate (p.root o) x} :=
    by_contra fun h => ok .anchor (.inr h)
  have projected : p.lifted o ∧ p.contractions o :=
    by_contra fun h => ok .projection ⟨valid, full, good.1, h⟩
  exact ⟨v.anchors o ha projected.1 projected.2, unique,
    v.evaluation o ha projected.2⟩

theorem common_parent (v : p.Checks) (clean : ∀ i, ¬ p.fault i) :
    ¬ p.toTranscript.Bad := by
  apply not_not.mpr
  rintro c ⟨o, ha, rfl⟩
  obtain ⟨hc, unique, _⟩ := p.recover v clean o ha
  refine ⟨p.extracted o, hc, fun _ hy => unique hy hc, ?_⟩
  intro q hq e
  obtain ⟨cq, _, ev⟩ := p.recover v clean q hq
  rw [e] at cq
  have same : p.extracted q = p.extracted o := unique cq hc
  exact ⟨same, same ▸ ev⟩

end Trace

def flag (e : Prop) : ℚ := if e then 1 else 0

theorem flag_nonneg (e : Prop) : 0 ≤ flag e := by
  unfold flag
  split <;> norm_num

theorem flag_le_one (e : Prop) : flag e ≤ 1 := by
  unfold flag
  split <;> norm_num

theorem flag_union [Fintype I] (e : I → Prop) (h : ∃ i, e i) :
    1 ≤ ∑ i, flag (e i) := by
  obtain ⟨i, hi⟩ := h
  exact le_trans (by simp [flag, hi] : 1 ≤ flag (e i))
    (single_le_sum (f := fun j => flag (e j)) (fun _ _ => flag_nonneg _) (mem_univ i))

def Trace.loss (p : Trace I O C X M) := flag (p.stopped ∨ p.toTranscript.Bad)

theorem Trace.localize [Fintype I] (p : Trace I O C X M)
    (v : ¬ p.stopped → p.Checks) :
    p.loss ≤ (∑ i, flag (p.stop i)) + ∑ i, flag (p.fault i) := by
  have ht : 0 ≤ ∑ i, flag (p.stop i) := sum_nonneg fun _ _ => flag_nonneg _
  have hk : 0 ≤ ∑ i, flag (p.fault i) := sum_nonneg fun _ _ => flag_nonneg _
  by_cases stop : p.stopped
  · exact (flag_le_one _).trans (le_add_of_le_of_nonneg (flag_union p.stop stop) hk)
  by_cases fail : ∃ i, p.fault i
  · exact (flag_le_one _).trans (le_add_of_nonneg_of_le ht (flag_union p.fault fail))
  have good := p.common_parent (v stop) (not_exists.mp fail)
  simpa only [loss, flag, ite_eq_right (not_or.mpr ⟨stop, good⟩)] using
    (show 0 ≤ (∑ i, flag (p.stop i)) + ∑ i, flag (p.fault i) from add_nonneg ht hk)

end RationalSwitch.Compose

