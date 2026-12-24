import ComposeBase

/-!
Post-gate tests are first charged at the key that reveals them. The regular
and repeated charges are reassigned to work and challenge reads respectively.
For guesses, route each proposed receipt to its first unknown quantity. This
permits several keys to make predictions about the same draw.
-/

open Finset
noncomputable section
namespace RationalSwitch.Compose
namespace History

variable {I : Type} [DecidableEq I] [Fintype I] (h : History I)

/-- Total charges on an address, indexed by the first unknown quantity. -/
def routed (f : I → ℚ) (i : I) : ℚ :=
  ∑ j ∈ h.guessed, if h.ticket j = i then f j else 0

theorem sum_routed (f : I → ℚ) : ∑ i, h.routed f i = ∑ j ∈ h.guessed, f j := by
  unfold routed
  rw [sum_comm]
  simp

def prediction (η : Bool → ℚ) (j : I) := if h.hit j then ξ η else 0

def tests (β : ℚ) (η : Bool → ℚ) (i : I) : ℚ :=
  onRead h.keys (fun _ => β) i +
  onRead h.regular (fun j => η (h.gate (h.ticket j))) i +
  onRead h.repeated (fun _ => ξ η) i +
  onRead h.guessed (h.prediction η) i

def won (η : Bool → ℚ) := onRead h.success (fun i => η (h.gate i))
def attempts (η : Bool → ℚ) := onRead h.work (fun _ => α η)
def reused (η : Bool → ℚ) := onRead h.irregular (fun _ => 2^64 * ξ η)
def challenges (t : ℚ) (η : Bool → ℚ) :=
  onRead h.keys (fun _ => 2^64 * ξ η * t / 2^256)
def matched (η : Bool → ℚ) := h.routed (h.prediction η)
def predictions (η : Bool → ℚ) := h.routed (fun _ => ξ η / 2^256)

variable {t : ℚ} {η : Bool → ℚ}

theorem regular_bound (v : h.Valid t) (he : ∀ b, 0 ≤ η b) :
    (∑ i, onRead h.regular (fun j => η (h.gate (h.ticket j))) i) ≤
      ∑ i, h.won η i := by
  unfold won
  rw [total, total, ← sum_image (f := fun i => η (h.gate i)) v.regularUnique]
  exact sum_le_sum_of_subset_of_nonneg
    (image_subset_iff.mpr fun _ hj => v.regularPaid hj) fun _ _ _ => he _

theorem repeat_bound (v : h.Valid t) (hx : 0 ≤ ξ η) :
    (∑ i, onRead h.repeated (fun _ => ξ η) i) ≤ ∑ i, h.reused η i := by
  unfold reused
  rw [flat, flat, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.repeated_bound v) hx

/-- Reassign all paid tests pathwise before averaging the successes.
No estimate charges a test only when a proof ultimately verifies. -/
theorem reassign (v : h.Valid t) (β : ℚ) (he : ∀ b, 0 ≤ η b) :
    (∑ i, h.tests β η i) ≤
      β * h.N + (∑ i, h.won η i) + (∑ i, h.reused η i) + ∑ i, h.matched η i := by
  unfold tests matched
  simp only [sum_add_distrib, sum_routed]
  rw [flat, mul_comm _ β, total h.guessed]
  exact add_le_add (add_le_add (add_le_add le_rfl (h.regular_bound v he))
    (h.repeat_bound v ((he false).trans (le_max_left _ _)))) le_rfl

theorem key_bound (v : h.Valid t) (β : ℚ) (he : ∀ b, 0 ≤ η b) :
    β * h.N + (∑ i, h.attempts η i) + (∑ i, h.challenges t η i) +
      (∑ i, h.predictions η i) ≤
    α η * h.D + (β + ξ η * (1 + 2^64 * t) / 2^256) * h.N := by
  have hx : 0 ≤ ξ η := (he false).trans (le_max_left _ _)
  have hpred : (h.guessed.card : ℚ) ≤ h.keys.card := by
    exact_mod_cast card_le_card v.guessedKeys
  unfold attempts challenges predictions D N
  rw [flat, flat, sum_routed, sum_const, nsmul_eq_mul]
  refine le_trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hpred (by positivity : 0 ≤ ξ η / 2^256))) ?_
  exact le_of_eq (by ring)

end History
end RationalSwitch.Compose

