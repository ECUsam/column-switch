import JournalStable
import JournalValid

/-! A complete adaptive first-use accounting layer. Both the valid ledger
and the conditional work laws are computed from the same program. No
assumption of an independent allocation among sessions occurs here. -/
open Finset
open scoped Classical
noncomputable section
namespace RationalSwitch.Journal
open Compose

variable {I H R : Type} {A : I → Type} [DecidableEq I]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (s : Layout A)
    (p : Joint.Program A H R) (w : Tape A) (i : I)

theorem work_view : WorkView (vary (log s p) w i) i := by
  by_cases active : i ∈ calls p w ∧ (s.code i).isWork
  · refine Or.inr ⟨gate s w (calls p w) i, s.pivot i, ?_, ?_⟩
    · intro a
      exact mem_filter.mpr ⟨List.mem_toFinset.mpr ((adaptive p w i a).2.mpr active.1),
        active.2⟩
    · intro a ha
      have fixed := gate_before s p w i a active.2
      refine ⟨fixed, ?_⟩
      have h := (mem_filter.mp ha).2.2
      change s.low (s.word (Function.update w i a) i) <
        cut (gate s (Function.update w i a) (calls p (Function.update w i a)) i) at h
      rw [fixed, Layout.word, Function.update_self] at h
      exact h
  · left
    intro a
    constructor
    · intro hi
      obtain ⟨seen, work⟩ := mem_filter.mp hi
      exact active ⟨(adaptive p w i a).2.mp (List.mem_toFinset.mp seen), work⟩
    · intro hi
      obtain ⟨seen, work, _⟩ := mem_filter.mp hi
      exact active ⟨(adaptive p w i a).2.mp (List.mem_toFinset.mp seen), work⟩

theorem gate_view {t : ℚ} (ht : cost s p w ≤ t) : GateView (vary (log s p) w i) i t := by
  by_cases active : i ∈ calls p w ∧ (s.code i).isKey
  · refine Or.inr ⟨s.draw i, targets s w (calls p w) i, ?_, ?_, ?_⟩
    · rw [budget] at ht
      apply le_trans _ ht
      apply Nat.cast_le.mpr
      apply card_image_le.trans
      apply card_le_card
      intro j hj
      exact List.mem_toFinset.mpr (first_seen (List.mem_toFinset.mp (mem_filter.mp hj).1))
    · intro a
      exact mem_filter.mpr ⟨List.mem_toFinset.mpr ((adaptive p w i a).2.mpr active.1),
        active.2⟩
    · intro a ha
      have h := (mem_filter.mp ha).2.2
      change collision s (Function.update w i a) (calls p (Function.update w i a)) i at h
      unfold collision at h
      rw [targets_before s p w i a i (Or.inl rfl), Layout.word, Function.update_self] at h
      exact h
  · left
    intro a
    constructor
    · intro hi
      obtain ⟨seen, key⟩ := mem_filter.mp hi
      exact active ⟨(adaptive p w i a).2.mp (List.mem_toFinset.mp seen), key⟩
    · intro hi
      obtain ⟨seen, key, _⟩ := mem_filter.mp hi
      refine active ⟨(adaptive p w i a).2.mp (List.mem_toFinset.mp seen), ?_⟩
      cases e : s.code i <;> simp [e, Code.isGate, Code.isKey] at key ⊢

theorem guess_view (j : I) : GuessView (vary (log s p) w i) i j := by
  by_cases known : assigned (log s p w) i j
  · refine Or.inr ⟨s.draw i, guessWord s (calls p w) j,
      fun a => (resample_assigned s p w i a j known).1, ?_⟩
    intro a h
    obtain ⟨issued, same⟩ := resample_assigned s p w i a j known
    have eq := (assigned_unknown s i j issued).2.2
    let v := Function.update w i a
    change decide (s.word v (route s (calls p v) j) = guessWord s (calls p v) j) = true at h
    have key := of_decide_eq_true h
    unfold v at key
    rw [eq, same, Layout.word, Function.update_self] at key
    exact key
  · exact Or.inl fun a h => known ((stable_assigned s p w i a j).mp h)

theorem decisions {t : ℚ} (ht : ∀ v, cost s p v ≤ t) : Decisions (log s p) t :=
  ⟨work_view s p, fun v j => gate_view s p v j (ht v), guess_view s p⟩

end RationalSwitch.Journal
