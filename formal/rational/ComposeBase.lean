import Joint
import WorkLedger
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Positivity

/-!
Stopped histories and the deterministic part of the accounting in Section 5.
All sets of addresses count first uses. A ticket points from a paid key to
the work final, exceptional challenge, or first unknown quantity that paid it.
Different sets of tickets need not be independent.
-/
open Finset
noncomputable section
namespace RationalSwitch.Compose

def ξ (η : Bool → ℚ) := max (η false) (η true)
def α (η : Bool → ℚ) :=
  max (8083118338527113 * η false / 2^64) (4047105660233115 * η true / 2^64)

structure History (I : Type) where
  raw : Finset I
  work : Finset I
  perm : Finset I
  keys : Finset I
  external : ℕ
  clock : I → ℕ
  prior : I → ℕ
  workPrefix : I → I
  firstEdge : I → I
  gate : I → Bool
  regular : Finset I
  success : Finset I
  repeated : Finset I
  irregular : Finset I
  guessed : Finset I
  ticket : I → I
  nonce : I → Fin (2^64)
  hit : I → Bool

variable {I : Type}

namespace History

variable (h : History I)

def M : ℚ := h.raw.card
def D : ℚ := h.work.card
def P : ℚ := h.perm.card
def N : ℚ := h.keys.card
def U : ℚ := h.external

/-- These are constraints on a single stopped log, including the triggering read.
The exceptional challenge is identified together with a 64-bit nonce. -/
structure Valid (t : ℚ) : Prop where
  budget : h.M + h.D + h.P + h.U ≤ t
  prefixExists : Set.MapsTo h.workPrefix h.work h.raw
  prefixDistinct : Set.InjOn h.workPrefix h.work
  edgeExists : Set.MapsTo h.firstEdge h.keys h.perm
  edgeDistinct : Set.InjOn h.firstEdge h.keys
  priorBound : ∀ i ∈ h.raw, (h.prior i : ℚ) ≤ h.N + h.U
  regularPaid : Set.MapsTo h.ticket h.regular h.success
  regularUnique : Set.InjOn h.ticket h.regular
  successWork : h.success ⊆ h.work
  repeatPaid : Set.MapsTo h.ticket h.repeated h.irregular
  repeatUnique : Set.InjOn (fun j => (h.ticket j, h.nonce j)) h.repeated
  irregularKeys : h.irregular ⊆ h.keys
  guessedKeys : h.guessed ⊆ h.keys

theorem count {t : ℚ} (v : h.Valid t) : h.D ≤ h.M ∧ h.N ≤ h.P := by
  unfold D M N P
  constructor
  · exact_mod_cast card_le_card_of_injOn h.workPrefix v.prefixExists v.prefixDistinct
  · exact_mod_cast card_le_card_of_injOn h.firstEdge v.edgeExists v.edgeDistinct

theorem repeated_bound {t : ℚ} (v : h.Valid t) :
    (h.repeated.card : ℚ) ≤ h.irregular.card * 2^64 := by
  have aux : h.repeated.card ≤ (h.irregular ×ˢ (univ : Finset (Fin (2^64)))).card := by
    apply card_le_card_of_injOn (fun j => (h.ticket j, h.nonce j)) _ v.repeatUnique
    exact fun _ hi => mem_product.mpr ⟨v.repeatPaid hi, mem_univ _⟩
  rw [card_product, card_univ, Fintype.card_fin] at aux
  exact_mod_cast aux

def earlier (s : Finset I) (i : I) : ℚ :=
  ∑ j ∈ s, if h.clock j < h.clock i then 1 else 0

/-- A strictly earlier pair is charged at most once, even with ties in the clock. -/
theorem pairs (s : Finset I) :
    (∑ i ∈ s, h.earlier s i) ≤ s.card * ((s.card : ℚ) - 1) / 2 := by
  classical
  let f := fun i j => if h.clock j < h.clock i then (1 : ℚ) else 0
  have bound (i j : I) : f i j + f j i ≤ 1 - (if i = j then 1 else 0) := by
    by_cases e : i = j
    · simp [e, f]
    by_cases a : h.clock j < h.clock i
    · simp [e, f, a, not_lt.mpr a.le]
    simp only [f, ite_eq_right e, ite_eq_right a, zero_add, sub_zero]
    split <;> norm_num
  have z : (∑ i ∈ s, ∑ j ∈ s, (f i j + f j i)) ≤
      ∑ i ∈ s, ∑ j ∈ s, (1 - (if i = j then (1 : ℚ) else 0)) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => bound i j
  have eval (i : I) (hi : i ∈ s) :
      (∑ j ∈ s, (1 - (if i = j then (1 : ℚ) else 0))) = (s.card : ℚ) - 1 := by
    rw [sum_sub_distrib, sum_ite_eq, ite_eq_left hi, sum_const, nsmul_eq_mul, mul_one]
  rw [sum_congr rfl eval, sum_const, nsmul_eq_mul] at z
  simp only [sum_add_distrib] at z
  rw [sum_comm (f := fun i j => f j i)] at z
  change (∑ i ∈ s, ∑ j ∈ s, f i j) ≤ _
  linarith only [z]

variable [DecidableEq I] [Fintype I]

def onRead (s : Finset I) (f : I → ℚ) (i : I) : ℚ := if i ∈ s then f i else 0

theorem total (s : Finset I) (f : I → ℚ) : ∑ i, onRead s f i = ∑ i ∈ s, f i := by
  simp only [onRead, sum_ite_mem, univ_inter]

theorem flat (s : Finset I) (a : ℚ) : ∑ i, onRead s (fun _ => a) i = s.card * a := by
  rw [total, sum_const, nsmul_eq_mul]

def tree (B : ℚ) : I → ℚ := onRead h.raw fun i =>
  (h.earlier h.raw i + h.prior i + B) / 2^256

def permutation (d : ℚ) : I → ℚ := onRead h.perm fun i =>
  (h.earlier h.perm i + 1) / (2^256 * d)

theorem tree_bound {t : ℚ} (v : h.Valid t) (B : ℚ) :
    ∑ i, h.tree B i ≤
      (h.M * (h.M - 1) / 2 + h.M * (h.N + h.U) + h.M * B) / 2^256 := by
  unfold tree
  rw [total, ← sum_div, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply add_le_add (add_le_add (h.pairs h.raw) _) le_rfl
  simpa only [M, nsmul_eq_mul] using
    sum_le_card_nsmul h.raw (fun i => (h.prior i : ℚ)) (h.N + h.U) v.priorBound

theorem perm_bound {d : ℚ} (hd : 0 < d) :
    ∑ i, h.permutation d i ≤ h.P * (h.P + 1) / (2 * 2^256 * d) := by
  unfold permutation P
  rw [total, ← sum_div, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
  refine le_trans (div_le_div_of_nonneg_right
    (add_le_add_left (h.pairs h.perm) (h.perm.card : ℚ)) (by positivity)) ?_
  exact le_of_eq (by ring)

end History
end RationalSwitch.Compose

