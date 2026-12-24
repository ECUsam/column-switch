import ComposeSum
import JointSource
import Mathlib.Order.Interval.Finset.Fin

/-!
Three first-use facts for Appendix C. The inputs describe the decision made
before a digest or a challenge is drawn. They do not assume bounds on
success, irregularity, guessed keys, or global independence of the tests.
-/
open Finset
noncomputable section
namespace RationalSwitch.Compose

def limit (b : Bool) : ℕ := if b then 4047105660233115 else 8083118338527113

def cut (b : Bool) : Fin (2^64) :=
  ⟨limit b, by cases b <;> decide +kernel⟩

variable {I : Type} [Fintype I] [DecidableEq I] {X : Type} [Fintype X] [Nonempty X]
variable {η : Bool → ℚ} {t : ℚ}

def WorkView (l : X → History I) (i : I) : Prop :=
  (∀ a, i ∉ (l a).work ∧ i ∉ (l a).success) ∨
  ∃ (b : Bool) (r : Joint.Source X (Fin (2^64))),
    (∀ a, i ∈ (l a).work) ∧
    ∀ a, i ∈ (l a).success → (l a).gate i = b ∧ r.read a < cut b

def GateView (l : X → History I) (i : I) (t : ℚ) : Prop :=
  (∀ a, i ∉ (l a).keys ∧ i ∉ (l a).irregular) ∨
  ∃ (r : Joint.Source X (Fin (2^256))) (targets : Finset (Fin (2^256))),
    (targets.card : ℚ) ≤ t ∧ (∀ a, i ∈ (l a).keys) ∧
    ∀ a, i ∈ (l a).irregular → r.read a ∈ targets

def assigned (l : History I) (i j : I) := j ∈ l.guessed ∧ l.ticket j = i

/-- A prediction is made before its first unknown coordinate is drawn.
Several predictions may point to the same draw, even with equal targets. -/
def GuessView (l : X → History I) (i j : I) : Prop :=
  (∀ a, ¬ assigned (l a) i j) ∨
  ∃ (r : Joint.Source X (Fin (2^256))) (guess : Fin (2^256)),
    (∀ a, assigned (l a) i j) ∧
    ∀ a, (l a).hit j = true → r.read a = guess

theorem limit_le (η : Bool → ℚ) (b : Bool) :
    η b * (limit b : ℚ) / 2^64 ≤ α η := by
  rw [mul_comm]
  cases b
  · simpa only [α, limit, Bool.false_eq_true, ite_false, Nat.cast_ofNat] using
      (le_max_left (8083118338527113 * η false / 2^64) (4047105660233115 * η true / 2^64))
  · simpa only [α, limit, ite_true, Nat.cast_ofNat] using
      (le_max_right (8083118338527113 * η false / 2^64) (4047105660233115 * η true / 2^64))

omit [Fintype I] in
theorem work_count {l : X → History I} {i : I} (he : ∀ b, 0 ≤ η b)
    (v : WorkView l i) :
    ∑ a, (l a).won η i ≤ ∑ a, (l a).attempts η i := by
  rcases v with v | ⟨b, r, active, win⟩
  · exact sum_le_sum fun a _ => by
      simp [History.won, History.attempts, History.onRead, (v a).1, (v a).2]
  have size : ((Iio (cut b)).card : ℚ) ≤ (limit b : ℚ) := by
    simp [cut]
  refine (r.hit (Iio (cut b)) (fun a => (l a).won η i) size (he b) ?_).trans ?_
  rotate_left
  · apply sum_le_sum
    intro a _
    simpa only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, History.attempts,
      History.onRead, ite_eq_left (active a)] using limit_le η b
  · intro a
    by_cases h : i ∈ (l a).success
    · obtain ⟨hb, hh⟩ := win a h
      simp [History.won, History.onRead, h, hb, hh]
    · simp only [History.won, History.onRead, ite_eq_right h]
      split
      · exact he b
      · exact le_rfl

omit [Fintype I] in
theorem repeat_count {l : X → History I} {i : I} (hx : 0 ≤ ξ η)
    (v : GateView l i t) :
    ∑ a, (l a).reused η i ≤ ∑ a, (l a).challenges t η i := by
  rcases v with v | ⟨r, targets, small, active, hit⟩
  · exact sum_le_sum fun a _ => by
      simp [History.reused, History.challenges, History.onRead, (v a).1, (v a).2]
  have hp : 0 ≤ 2^64 * ξ η := mul_nonneg (by norm_num) hx
  refine (r.hit targets (fun a => (l a).reused η i) small hp ?_).trans ?_
  rotate_left
  · apply sum_le_sum
    intro a _
    simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, History.challenges,
      History.onRead, ite_eq_left (active a), le_refl]
  · intro a
    by_cases h : i ∈ (l a).irregular
    · simp [History.reused, History.onRead, h, hit a h]
    · simp only [History.reused, History.onRead, ite_eq_right h]
      split
      · exact hp
      · exact le_rfl

open scoped Classical

def portion (l : History I) (i j : I) (x : ℚ) : ℚ :=
  if assigned l i j then x else 0

theorem pieces (l : History I) (i : I) (f : I → ℚ) :
    l.routed f i = ∑ j, portion l i j (f j) := by
  rw [History.routed, ← sum_filter_of_ne (s := univ) (p := fun j => j ∈ l.guessed)
    (f := fun j => portion l i j (f j)) (by
      intro j _ hj
      by_contra h
      simp [portion, assigned, h] at hj)]
  simp only [filter_mem_eq_inter, univ_inter]
  exact sum_congr rfl fun j hj => by simp [portion, assigned, hj]

theorem guess_count {l : X → History I} {i : I} (hx : 0 ≤ ξ η)
    (v : ∀ j, GuessView l i j) :
    ∑ a, (l a).matched η i ≤ ∑ a, (l a).predictions η i := by
  simp only [History.matched, History.predictions, pieces]
  rw [sum_comm, sum_comm (f := fun a j => portion (l a) i j (ξ η / 2^256))]
  apply sum_le_sum
  intro j _
  rcases v j with none | ⟨r, g, active, hit⟩
  · exact sum_le_sum fun a _ => by simp [portion, none a]
  have size : (({g} : Finset _).card : ℚ) ≤ 1 := by simp
  refine (r.hit {g} (fun a => portion (l a) i j ((l a).prediction η j)) size hx ?_).trans ?_
  rotate_left
  · exact sum_le_sum fun a _ => by
      simp only [portion, active a, ite_true, mul_one, Fintype.card_fin, Nat.cast_pow,
        Nat.cast_ofNat, le_refl]
  · intro a
    by_cases h : (l a).hit j = true
    · simp [portion, active a, History.prediction, h, hit a h]
    · simp only [portion, active a, ite_true, History.prediction, ite_eq_right h]
      split
      · exact hx
      · exact le_rfl

variable {A : I → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

def vary (log : Tape A → History I) (w : Tape A) (i : I) (a : A i) :=
  log (Function.update w i a)

structure Decisions (log : Tape A → History I) (t : ℚ) : Prop where
  work : ∀ w i, WorkView (vary log w i) i
  gate : ∀ w i, GateView (vary log w i) i t
  guess : ∀ w i j, GuessView (vary log w i) i j

theorem Decisions.fibres {log : Tape A → History I} (d : Decisions log t)
    (he : ∀ b, 0 ≤ η b) :
    Fibre (fun w => (log w).won η) (fun w => (log w).attempts η) ∧
    Fibre (fun w => (log w).reused η) (fun w => (log w).challenges t η) ∧
    Fibre (fun w => (log w).matched η) (fun w => (log w).predictions η) := by
  have hx : 0 ≤ ξ η := (he false).trans (le_max_left _ _)
  exact ⟨fun w i => work_count he (d.work w i),
    fun w i => repeat_count hx (d.gate w i), fun w i => guess_count hx (d.guess w i)⟩

end RationalSwitch.Compose
