import PhaseHook

/-! Recover the actual state strictly before the first instruction
reading k from the other coordinates. A later lookup observes the
same state for purposes of billing this key. -/
open Function
open scoped Classical
noncomputable section
namespace CST2.PhaseDeskTime
open GatePath GateOrder PhaseKeys
set_option maxHeartbeats 2800000
set_option maxRecDepth 7100

variable {J H : Type} [DecidableEq J] {Y : J → Type}
   (M : FreshOrder.Machine Y H) (s : H) (w : ∀ j, Y j) {t : ℕ} {k : J}

theorem seen_before (i : Fin t) (h : M.pick (state M w i.val s) = some k) :
    k ∈ FreshOrder.keys M w t s := by
  rw [occurs]
  by_cases old : k ∈ FreshOrder.keys M w i.val s
  · obtain ⟨j,hj,hf⟩ := (occurs M s w i.val k).mp old
    exact ⟨j,lt_trans hj i.isLt,hf⟩
  · exact ⟨i.val,i.isLt,h,old⟩

theorem at_first {i : ℕ} (hi : i < t) (h : fresh M s w i k) :
    FreshOrder.first M k w t s = some (state M w i s) := by
  induction i generalizing t s with
  | zero =>
    cases t with
    | zero => omega
    | succ t =>
      have read : M.pick s = some k := h.1
      simp [FreshOrder.first,read,state]
  | succ i ih =>
    cases t with
    | zero => omega
    | succ t =>
      cases he : M.pick s with
      | none =>
        have z := h.1
        simp [state,he] at z
      | some j =>
        have nd : k ≠ j ∧ k ∉ FreshOrder.keys M w i (M.step s j (w j)) := by
          simpa [FreshOrder.keys,he] using h.2
        have nxt : fresh M (M.step s j (w j)) w i k := by
          exact ⟨by simpa [state,he] using h.1,nd.2⟩
        simpa only [FreshOrder.first,state,he,ite_eq_right nd.1.symm] using
          ih _ (Nat.lt_of_succ_lt_succ hi) nxt

variable [∀ j, Nonempty (Y j)]

def patch (k : J) (ctx : Other Y k) : ∀ j, Y j :=
  fun j => if h : j = k then h.symm ▸ Classical.arbitrary (Y k) else ctx j h

theorem patch_erase (k : J) :
    patch k (erase k w) = update w k (Classical.arbitrary (Y k)) := by
  funext j
  by_cases h : j = k
  · subst j
    simp [patch]
  · simp [patch,erase,h]

def before (t : ℕ) (k : J) (ctx : Other Y k) : Option H :=
  FreshOrder.first M k (patch k ctx) t s

theorem before_eq (t : ℕ) (k : J) :
    before M s t k (erase k w) = FreshOrder.first M k w t s := by
  rw [before,patch_erase,FreshOrder.first_update]

theorem actual {i : ℕ} (hi : i < t) (h : fresh M s w i k) :
    before M s t k (erase k w) = some (state M w i s) := by
  rw [before_eq,at_first M s w hi h]

end CST2.PhaseDeskTime
#print axioms CST2.PhaseDeskTime.seen_before
#print axioms CST2.PhaseDeskTime.at_first
#print axioms CST2.PhaseDeskTime.patch_erase
#print axioms CST2.PhaseDeskTime.before_eq
#print axioms CST2.PhaseDeskTime.actual
