import FreshOrder
import GateSplit

/-! Appendix B.3. At any finite step of an adaptive machine an untouched
coordinate can be resampled on the actual history fiber. This discharges
the Unread premises for both kinds of gate guesses, including when a
descendant key is selected before the challenge that it purports to use. -/
open Finset Function
open scoped Classical
noncomputable section
namespace CST2.GateOrder
open Filtration FreshOrder GateCharge ProductAverage

variable {K : Type} [DecidableEq K] {Y : K → Type} {S : Type}

/-- The state immediately before the next read, or the stopped state. -/
def state (M : Machine Y S) (w : ∀ i, Y i) : ℕ → S → S
  | 0, s => s
  | n+1, s =>
    match M.pick s with
    | none => s
    | some i => state M w n (M.step s i (w i))

/-- State contains the ordered public log. Remember the set of distinct
coordinates explicitly so that no injectivity of machine transitions
or completeness of the state encoding is needed. -/
def snapshot (M : Machine Y S) (n : ℕ) (s : S) (w : ∀ i, Y i) :=
  (keys M w n s, state M w n s)

def history (M : Machine Y S) (n : ℕ) (s : S) : Setoid (∀ i, Y i) :=
  Setoid.ker (snapshot M n s)

variable (M : Machine Y S) {k j : K} {x : ∀ i, Y i} {n : ℕ} {s : S}

theorem unchanged (hk : k ∉ keys M x n s) (b : Y k) :
    snapshot M n s (update x k b) = snapshot M n s x := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    cases hp : M.pick s with
    | none => simp [snapshot,keys,state,hp]
    | some i =>
      have h : k ≠ i ∧ k ∉ keys M x n (M.step s i (x i)) := by
        simpa [keys,hp] using hk
      have he := ih h.2
      obtain ⟨heq,hs⟩ := Prod.mk.inj he
      simp only [snapshot,keys,state,hp,update_of_ne h.1.symm,heq,hs]

theorem absent (hk : k ∉ keys M x n s) :
    Unread (history M n s) x k := by
  intro w b
  change snapshot M n s x = snapshot M n s (update w k b) ↔
    snapshot M n s x = snapshot M n s w
  have ne (y : ∀ i, Y i) (h : snapshot M n s x = snapshot M n s y) :
      k ∉ keys M y n s := by
    have he : keys M x n s = keys M y n s := congrArg Prod.fst h
    exact he ▸ hk
  constructor
  · intro h
    have hn := mt (FreshOrder.eligible M k w b n s).mpr (ne _ h)
    exact h.trans (unchanged M hn b)
  · intro h
    exact h.trans (unchanged M (ne _ h) b).symm

variable [Fintype K] [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]
    {U : Type} [Fintype U] [Nonempty U] {C : ℕ} {ξ : ℚ}
    {word : (∀ i, Y i) → Fin C}

theorem fresh_label (hk : k ∉ keys M x n s) (e : Y k ≃ Fin C × U)
    (read : ∀ w, (history M n s).r x w → word w = (e (w k)).1) (d : Fin C) :
    avg (history M n s) (ind fun w => word w = d) x ≤ 1 / C :=
  tape_atom (absent M hk) e read d

theorem fresh_low (hk : k ∉ keys M x n s) (e : Y k ≃ Fin C × U)
    (read : ∀ w, (history M n s).r x w → word w = (e (w k)).1) (d : ℕ) :
    avg (history M n s) (ind fun w => (word w).val = d) x ≤ 1 / C :=
  tape_low (absent M hk) e read d

/-- k is the first unknown word and j is a distinct fresh post-gate key.
The word can be a challenge block or a work digest. For each private
completion with the guessed word, it suffices to bound a single j-draw. -/
theorem guessed (hk : k ∉ keys M x n s) (hj : j ∉ keys M x n s)
    (hne : k ≠ j) (e : Y k ≃ Fin C × U)
    (read : ∀ w, (history M n s).r x w → word w = (e (w k)).1)
    (d : Fin C) (A : (∀ i, Y i) → Prop)
    (forces : ∀ w, (history M n s).r x w → A w → word w = d)
    (fee : ∀ w, (history M n s).r x w → word w = d →
      prob (fun b => A (update w j b)) ≤ ξ) :
    Guess (history M n s) x A C ξ :=
  tape_guess (absent M hk) (absent M hj) hne e read d A forces fee

theorem joint (hk : k ∉ keys M x n s) (hj : j ∉ keys M x n s)
    (hne : k ≠ j) (e : Y k ≃ Fin C × U)
    (read : ∀ w, (history M n s).r x w → word w = (e (w k)).1)
    (d : Fin C) (A : (∀ i, Y i) → Prop) (hξ : 0 ≤ ξ)
    (forces : ∀ w, (history M n s).r x w → A w → word w = d)
    (fee : ∀ w, (history M n s).r x w → word w = d →
      prob (fun b => A (update w j b)) ≤ ξ) :
    avg (history M n s) (ind A) x ≤ ξ / C :=
  unknown (guessed M hk hj hne e read d A forces fee) hξ

end CST2.GateOrder

#print axioms CST2.GateOrder.unchanged
#print axioms CST2.GateOrder.absent
#print axioms CST2.GateOrder.fresh_label
#print axioms CST2.GateOrder.fresh_low
#print axioms CST2.GateOrder.guessed
#print axioms CST2.GateOrder.joint
