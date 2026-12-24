import ComposeCharge
import ComposeTrace
import JointCoupling
import Numeric

/-!
The probability space is the entire finite dependent tape. First integrate
the local freezing stops and protocol tests. Reassign their work tickets
pathwise, then resample the paying addresses. The budget is imposed on
each path of the same simulation, before taking a mean. Finally transfer
from the true law by the local comparison tree in JointCoupling.
-/
open Finset
noncomputable section
namespace RationalSwitch.Compose

structure Rates (t B β : ℚ) (η : Bool → ℚ) : Prop where
  start : 1 ≤ t
  finish : t ≤ 2^128
  bases : 0 ≤ B
  cap : B ≤ 327679
  tests : ∀ i, 0 ≤ η i
  nonneg : 0 ≤ β
  small : 2^128 * β ≤ 1/10000
  largest : ξ η ≤ 1/2^115
  gates : 2^128 * α η ≤ 54268/100000

variable {I O C X M : Type} [DecidableEq I] [Fintype I]
variable {t B β : ℚ} {η : Bool → ℚ}

def History.debit (h : History I) (t B β : ℚ) (η : Bool → ℚ) :=
  β * h.N + (∑ i, h.attempts η i) + (∑ i, h.challenges t η i) +
  (∑ i, h.predictions η i) +
  ((∑ i, h.tree B i) + (∑ i, h.permutation (Numeric.correction t) i))

theorem History.path (h : History I) (v : h.Valid t) (r : Rates t B β η) :
    h.debit t B β η < 522 / 1000 * t / 2^128 := by
  obtain ⟨hd, hd1, hb, ha⟩ := Numeric.budget r.start r.finish r.cap r.largest
  obtain ⟨hm, hn⟩ := h.count v
  have ht : 0 < t := lt_of_lt_of_le (by norm_num) r.start
  have hp : h.M = 0 ∨ 1 ≤ h.M := by
    unfold History.M
    exact_mod_cast (show h.raw.card = 0 ∨ 1 ≤ h.raw.card from
      or_iff_not_imp_left.mpr Nat.one_le_iff_ne_zero.mpr)
  have hx : 0 ≤ ξ η := (r.tests false).trans (le_max_left _ _)
  have hfee : 0 ≤ β + ξ η * (1 + 2^64 * t) / 2^256 :=
    add_nonneg r.nonneg (by positivity)
  have lower := add_le_add (h.key_bound v β r.tests)
    (add_le_add (h.tree_bound v B) (h.perm_bound hd))
  exact lower.trans_lt (WorkLedger.strictCharge ht (Nat.cast_nonneg _) hm hp
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hn v.budget
    (by norm_num) hd hd1 r.bases hfee r.gates r.small hb ha)

variable {A : I → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

abbrev Tape {I : Type} (A : I → Type) := ∀ i, A i

/-- Fix every address except one and range over all answers there.
Repeated or future reads may share the same entry. -/
def Fibre (loss price : Tape A → I → ℚ) : Prop :=
  ∀ (w : Tape A) (i : I),
    (∑ a : A i, loss (Function.update w i a) i) ≤
      ∑ a : A i, price (Function.update w i a) i

theorem Fibre.integrate {loss price : Tape A → I → ℚ} (h : Fibre loss price) :
    (∑ w, ∑ i, loss w i) ≤ ∑ w, ∑ i, price w i :=
  Joint.exchange loss price h

private theorem combine {l s f r u b x y z dx dy dz : ℚ}
    (loc : l ≤ s + f) (raw : s ≤ r) (tests : f ≤ u) (pay : u ≤ b + x + y + z)
    (work : x ≤ dx) (repeated : y ≤ dy) (predicted : z ≤ dz) (p : ℚ) :
    l + p ≤ b + dx + dy + dz + (r + p) := by
  rw [← add_assoc, add_comm (b + dx + dy + dz)]
  exact add_le_add (loc.trans (add_le_add raw (tests.trans (pay.trans
    (add_le_add (add_le_add (add_le_add le_rfl work) repeated) predicted))))) le_rfl

structure Simulation (A : I → Type) (O C X M : Type) where
  log : Tape A → History I
  run : Tape A → Trace I O C X M

namespace Simulation
variable (s : Simulation A O C X M)

/-- Four local obligations that do not depend on the algebraic tests.
Each is an inequality on the fibre of a *single* resampled address.
The last inequality includes all receipt predictions of this draw. -/
structure Oracle (t B : ℚ) (η : Bool → ℚ) : Prop where
  valid : ∀ w, (s.log w).Valid t
  checks : ∀ w, ¬ (s.run w).stopped → (s.run w).Checks
  freeze : Fibre (fun w i => flag ((s.run w).stop i)) (fun w => (s.log w).tree B)
  work : Fibre (fun w => (s.log w).won η) (fun w => (s.log w).attempts η)
  repeatGate : Fibre (fun w => (s.log w).reused η) (fun w => (s.log w).challenges t η)
  guessed : Fibre (fun w => (s.log w).matched η) (fun w => (s.log w).predictions η)

def Tests (β : ℚ) (η : Bool → ℚ) :=
  Fibre (fun w i => flag ((s.run w).fault i)) (fun w => (s.log w).tests β η)

def price (t : ℚ) (w : Tape A) := ∑ i, (s.log w).permutation (Numeric.correction t) i

set_option maxHeartbeats 800000 in
theorem integrate (r : Rates t B β η) (o : s.Oracle t B η) (k : s.Tests β η) :
    (∑ w, ((s.run w).loss + s.price t w)) ≤ ∑ w, (s.log w).debit t B β η := by
  have loc := sum_le_sum (s := (univ : Finset (Tape A)))
    (fun w _ => (s.run w).localize (o.checks w))
  have pay := sum_le_sum (s := (univ : Finset (Tape A)))
    (fun w _ => (s.log w).reassign (o.valid w) β r.tests)
  unfold Tests at k
  simp only [History.debit, price, sum_add_distrib] at loc pay ⊢
  exact combine loc o.freeze.integrate k.integrate pay o.work.integrate o.repeatGate.integrate
    o.guessed.integrate _

theorem simulated (r : Rates t B β η) (o : s.Oracle t B η) (k : s.Tests β η) :
    (∑ w, ((s.run w).loss + s.price t w)) / Fintype.card (Tape A) <
      522 / 1000 * t / 2^128 := by
  have ht : 0 < (Fintype.card (Tape A) : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_lt_iff₀ ht, mul_comm]
  refine (s.integrate r o k).trans_lt ?_
  have strict := sum_lt_sum_of_nonempty (s := (univ : Finset (Tape A))) univ_nonempty
    (fun w _ => (s.log w).path (o.valid w) r)
  simpa only [sum_const, nsmul_eq_mul, card_univ] using strict

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

def Compare (real : Ω → Transcript O C X M) (t : ℚ) :=
  Joint.Coupled (fun x => flag (real x).Bad) (fun w => (s.run w).loss) univ univ (s.price t)

theorem bound (real : Ω → Transcript O C X M)
    (r : Rates t B β η) (o : s.Oracle t B η) (k : s.Tests β η) (cmp : s.Compare real t) :
    (∑ x, flag (real x).Bad) / Fintype.card Ω < 522 / 1000 * t / 2^128 :=
  (Joint.transfer cmp (fun _ => flag_le_one _) (fun _ => flag_nonneg _)).trans_lt
    (s.simulated r o k)

end Simulation
end RationalSwitch.Compose

