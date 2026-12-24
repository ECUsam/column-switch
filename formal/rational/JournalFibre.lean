import JournalWire

/-! Lifting one reached address and one checked receipt to the entire fibre.
A post-gate read cannot alter the challenge or the digest named by its own
prefix. This remains true for a receipt seen before either of those reads. -/
open Finset
open scoped Classical
noncomputable section
namespace RationalSwitch.Journal
open Compose

variable {I H R : Type} {A : I → Type} [DecidableEq I]
  (s : Layout A) (p : Joint.Program A H R)

theorem reached {w : Tape A} {i : I}
    (seen : i ∈ calls p w) (key : (s.code i).isKey) :
    ∀ a, i ∈ (log s p (Function.update w i a)).keys :=
  fun a => mem_filter.mpr ⟨List.mem_toFinset.mpr ((adaptive p w i a).2.mpr seen), key⟩

theorem reached_of_key {w : Tape A} {i : I} (seen : i ∈ (log s p w).keys) :
    ∀ a, i ∈ (log s p (Function.update w i a)).keys := by
  obtain ⟨mem, key⟩ := mem_filter.mp seen
  exact reached s p (List.mem_toFinset.mp mem) key

theorem reached_once {w : Tape A} {i : I} (seen : ∃ a,
    i ∈ (log s p (Function.update w i a)).keys) :
    ∀ a, i ∈ (log s p (Function.update w i a)).keys := by
  obtain ⟨a, ha⟩ := seen
  intro b
  simpa using reached_of_key s p ha b

variable [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

theorem paid {w : Tape A} {j g : I} {c d : Digest} {u : Nonce} {b : Bool}
    (seen : j ∈ calls p w) (id : s.code j = .post g c u d) (key : s.code g = .gate b)
    (hc : (s.draw g).read (w g) = c)
    (hd : (s.draw (s.work c u)).read (w (s.work c u)) = d)
    (ok : s.low d < cut b) :
    ∀ a, (log s p (Function.update w j a)).authorized j b := by
  have ng : g ≠ j := by
    intro e
    rw [e, id] at key
    contradiction
  have nw : s.work c u ≠ j := by
    intro e
    have eq := s.work_code c u
    rw [e, id] at eq
    contradiction
  intro a
  refine authorized s p ((adaptive p w j a).2.mpr seen) id key ?_ ?_ ok
  · rw [Function.update_of_ne ng]
    exact hc
  · rw [Function.update_of_ne nw]
    exact hd

def Receipt (w : Tape A) (j : I) (b : Bool) : Prop :=
  j ∈ calls p w ∧ ∃ g c u d, s.code j = .post g c u d ∧ s.code g = .gate b ∧
    (s.draw g).read (w g) = c ∧ (s.draw (s.work c u)).read (w (s.work c u)) = d ∧
    s.low d < cut b

theorem paid_once {w : Tape A} {j : I} {b : Bool}
    (seen : ∃ a, Receipt s p (Function.update w j a) j b) :
    ∀ a, (log s p (Function.update w j a)).authorized j b := by
  obtain ⟨a, mem, g, c, u, d, id, key, hc, hd, ok⟩ := seen
  intro x
  simpa using paid s p mem id key hc hd ok x

end RationalSwitch.Journal
