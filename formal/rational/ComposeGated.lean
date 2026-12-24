import ComposeSampling

/-!
Concrete gate adapters. The hypotheses identify the fixed registered
support and the exact sampled equation on a decomposed address. Ticket
eligibility is a deterministic fact per read. It does not assume a
probability of winning work, hiding a prediction, or repeating a gate.
-/
open Finset
noncomputable section
namespace RationalSwitch.Compose
open Numeric

variable {I O C X M : Type} [DecidableEq I]

def History.authorized (h : History I) (i : I) (tail : Bool) : Prop :=
  (i ∈ h.regular ∧ h.gate (h.ticket i) = tail) ∨
  i ∈ h.repeated ∨ (i ∈ h.guessed ∧ h.hit i = true)

theorem History.ticketCost (h : History I) (i : I) (tail : Bool)
    {e : Bool → ℚ} (he : ∀ b, 0 ≤ e b) (ok : h.authorized i tail) :
    e tail ≤ h.tests 0 e i := by
  have hx : 0 ≤ ξ e := (he false).trans (le_max_left _ _)
  have mx : e tail ≤ ξ e := by
    cases tail
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hr : 0 ≤ onRead h.regular (fun j => e (h.gate (h.ticket j))) i := by
    unfold onRead
    split <;> first | exact he _ | exact le_rfl
  have hp : 0 ≤ onRead h.repeated (fun _ => ξ e) i := by
    unfold onRead
    split <;> first | exact hx | exact le_rfl
  have hg : 0 ≤ onRead h.guessed (h.prediction e) i := by
    unfold onRead prediction
    split_ifs <;> first | exact hx | exact le_rfl
  unfold tests
  have z : onRead h.keys (fun _ => 0) i = 0 := by simp [onRead]
  rw [z, zero_add]
  rcases ok with ⟨reg, tag⟩ | rep | ⟨guess, hit⟩
  · refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg ?_ hp) hg
    simp only [onRead, ite_eq_left reg, tag, le_refl]
  · refine le_add_of_le_of_nonneg (le_add_of_nonneg_of_le hr ?_) hg
    simpa only [onRead, ite_eq_left rep] using mx
  · refine le_add_of_nonneg_of_le (add_nonneg hr hp) ?_
    simpa only [onRead, ite_eq_left guess, prediction, hit, ite_true] using mx

def tailDraws (c : Bool) : ℕ := if c then 30 else 37
def headDraws (l : Bool) : ℕ := if l then 84 else 72
def headLen (l : Bool) : ℕ := if l then 98304 else 131072
def headMax (l : Bool) : ℕ := if l then 37099 else 42199
def tailMax (c : Bool) : ℕ := if c then 2100 else 1836

variable {Y Z F : Type} [Fintype Y] [Fintype Z] [Field F] [Fintype F]
  {k l c : Bool} {r : Y → Trace I O C X M} {h : Y → History I} {i : I}

private theorem byTicket (tail : Bool)
    (one : fixed r i (if tail then .tail else .head))
    (tickets : ∀ a, (h a).authorized i tail)
    (count : (∑ a, flag ((r a).fault i)) ≤ (Fintype.card Y : ℚ) * eta k l c tail) :
    ReadLaw k l c r h i := by
  refine .gated tail one (count.trans ?_)
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
  exact sum_le_sum fun a _ => (h a).ticketCost i tail (fees k l c).1 (tickets a)

theorem ReadLaw.tailHits
    (one : fixed r i .tail) (tickets : ∀ a, (h a).authorized i true)
    (view : Y ≃ Z × Indices (points c) (tailDraws c))
    (S : Z → Finset (Fin (points c)))
    (hit : ∀ z a, (r (view.symm (z, a))).fault i →
      (S z).card ≤ tailMax c ∧ ∀ j, a j ∈ S z) :
    ReadLaw k l c r h i := by
  refine byTicket true one tickets (residual view _ _ ?_)
  intro z
  have hn : 0 < points c := by cases c <;> decide
  have eq : eta k l c true = ((tailMax c : ℚ) / points c)^tailDraws c := by
    cases c <;> simp only [eta, tailMax, points, tailDraws, ite_true, Bool.false_eq_true,
      ite_false, Nat.cast_ofNat]
  rw [eq]
  exact everyHit hn (S z) _ (hit z)

theorem ReadLaw.headHits
    (one : fixed r i .head) (tickets : ∀ a, (h a).authorized i false)
    (q : (Fintype.card F : ℚ) = (prime k)^6)
    (view : Y ≃ Z × Indices (headLen l) (headDraws l) × Weights F (headDraws l))
    (S : Z → Finset (Fin (headLen l))) (e : Z → Indices (headLen l) (headDraws l) → F)
    (u : Z → Indices (headLen l) (headDraws l) → Weights F (headDraws l))
    (hit : ∀ z a v, (r (view.symm (z, a, v))).fault i →
      ((S z).card ≤ headMax l ∧ ∀ j, a j ∈ S z) ∨ cancels (e z a) (u z a) v) :
    ReadLaw k l c r h i := by
  refine byTicket false one tickets (residual view _ _ ?_)
  intro z
  have hn : 0 < headLen l := by cases l <;> decide
  have eq : eta k l c false =
      ((headMax l : ℚ) / headLen l)^headDraws l + 1 / Fintype.card F := by
    rw [q]
    cases l <;> simp only [eta, headMax, headLen, headDraws, ite_true,
      Bool.false_eq_true, ite_false, Nat.cast_ofNat]
  rw [eq]
  exact sampled hn (S z) (e z) (u z) _ (hit z)

end RationalSwitch.Compose

