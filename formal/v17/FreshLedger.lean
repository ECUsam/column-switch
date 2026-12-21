import GateOrder
import TapeFees

/-! Turn a finite adaptive machine into a work log. The inputs below
are identities on the machine and local certificates for just one
unread coordinate, with all other completions fixed. No conditional
probability of a full log or accepted transcript is an input. -/
open Finset Function
open scoped Classical
noncomputable section
namespace CST2.FreshLedger
open GateOrder FreshOrder Filtration ProductAverage TapeFees GateCharge GateMatch
set_option maxHeartbeats 1900000
set_option maxRecDepth 5800

variable {J S : Type} [DecidableEq J] {Y : J → Type} {c : ℕ}
  (M : Machine Y S) (s : S) (n : ℕ) (x : ∀ i, Y i)

def exposed (word : (∀ i, Y i) → Fin c) : Prop :=
  ∃ k, k ∉ FreshOrder.keys M x n s ∧ ∃ u : ℕ, 0 < u ∧ ∃ e : Y k ≃ Fin c × Fin u,
    ∀ w, (history M n s).r x w → word w = (e (w k)).1

variable [∀ i, Fintype (Y i)]

def paid (A : (∀ i, Y i) → Prop) (q : ℚ) (k : J) (w : ∀ i, Y i) : Prop :=
  ∃ f : Fee (Y k), f.amount ≤ q ∧ ∀ b, A (update w k b) → f.test b

def direct (A : (∀ i, Y i) → Prop) (q : ℚ) : Prop :=
  ∃ k, k ∉ FreshOrder.keys M x n s ∧ ∀ w, (history M n s).r x w → paid A q k w

def pending (A : (∀ i, Y i) → Prop) (c : ℕ) (q : ℚ) : Prop :=
  ∃ k j, k ∉ FreshOrder.keys M x n s ∧ j ∉ FreshOrder.keys M x n s ∧ k ≠ j ∧
  ∃ u : ℕ, 0 < u ∧ ∃ (e : Y k ≃ Fin c × Fin u) (d : Fin c),
    (∀ w, (history M n s).r x w → A w → (e (w k)).1 = d) ∧
    ∀ w, (history M n s).r x w → (e (w k)).1 = d → paid A q j w

theorem single (A : (∀ i, Y i) → Prop) (q : ℚ) (k : J) (w : ∀ i, Y i)
    (h : paid A q k w) : prob (fun b => A (update w k b)) ≤ q := by
  obtain ⟨f,hq,hc⟩ := h
  refine le_trans ?_ (f.bound.trans hq)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro b hb
  exact mem_filter.mpr ⟨mem_univ _,hc b (mem_filter.mp hb).2⟩

variable [Fintype J] [∀ i, Nonempty (Y i)]

theorem label {word : (∀ i, Y i) → Fin c} (h : exposed M s n x word) (d : Fin c) :
    avg (history M n s) (ind fun w => word w = d) x ≤ 1 / c := by
  obtain ⟨k,hk,u,hu,e,he⟩ := h
  let _ : Nonempty (Fin u) := ⟨⟨0,hu⟩⟩
  exact fresh_label M hk e he d

theorem low {word : (∀ i, Y i) → Fin c} (h : exposed M s n x word) (d : ℕ) :
    avg (history M n s) (ind fun w => (word w).val = d) x ≤ 1 / c := by
  obtain ⟨k,hk,u,hu,e,he⟩ := h
  let _ : Nonempty (Fin u) := ⟨⟨0,hu⟩⟩
  exact fresh_low M hk e he d

theorem known {A : (∀ i, Y i) → Prop} {q : ℚ} (h : direct M s n x A q) :
    avg (history M n s) (ind A) x ≤ q := by
  obtain ⟨k,hk,hc⟩ := h
  exact fresh_cost (absent M hk) A q fun w hw => single A q k w (hc w hw)

theorem unknown_key {A : (∀ i, Y i) → Prop} {q : ℚ} (h : pending M s n x A c q) :
    Guess (history M n s) x A c q := by
  obtain ⟨k,j,hk,hj,hne,u,hu,e,d,hf,hc⟩ := h
  let _ : Nonempty (Fin u) := ⟨⟨0,hu⟩⟩
  exact guessed M (word := fun w => (e (w k)).1) hk hj hne e (fun _ _ => rfl) d A hf
    (fun w hw he => single A q j w (hc w hw he))

end CST2.FreshLedger
#print axioms CST2.FreshLedger.single
#print axioms CST2.FreshLedger.label
#print axioms CST2.FreshLedger.low
#print axioms CST2.FreshLedger.known
#print axioms CST2.FreshLedger.unknown_key
