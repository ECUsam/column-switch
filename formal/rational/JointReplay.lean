import JointReplayBase

/-!
Derive the comparison premise of the Rational Switch theorem from local
prefix data. Common observations include strategy coins and compression
reads. Unreachable forward calls sample unused points. Reachable forward
and fresh inverse calls expose a rate and a surviving capacity. A leaf
either records the same transcript or has already triggered a freeze stop.
The paid set ensures each reached permutation address is debited at most once.
-/
open Finset
open scoped Classical
noncomputable section
namespace RationalSwitch.Joint
open Compose

variable {I O C X M Ω : Type} [DecidableEq I] [Fintype I]
    {A : I → Type}
    {s : Simulation A O C X M} {real : Ω → Transcript O C X M} {t : ℚ}

/-- The only link between true and simulated observations is the current
answer and a recursive certificate for each occupied common branch. -/
inductive Replay (s : Simulation A O C X M) (real : Ω → Transcript O C X M) (t : ℚ) :
    Finset Ω → Finset (Tape A) → Finset I → Prop
  | finish {l u paid}
      (same : ∀ x ∈ l, ∀ w ∈ u, (s.run w).stopped ∨ real x = (s.run w).toTranscript) :
      Replay s real t l u paid
  | common {l u paid} {D : Type} [Fintype D] {allowed : Finset D}
      (a : Ω → D) (b : Tape A → D) (left : Split l a allowed) (right : Split u b allowed)
      (next : ∀ d, (fibre l a d).Nonempty → (fibre u b d).Nonempty →
        Replay s real t (fibre l a d) (fibre u b d) paid) : Replay s real t l u paid
  | unreachable {l u paid} {R K : Type} [Fintype R] [Fintype K]
      (e : Exposure Ω R K) (b : Tape A → R × K)
      (pins : e.Pinned l) (right : Split u b e.available)
      (next : ∀ z, (fibre l e.answer z).Nonempty → (fibre u b z).Nonempty →
        Replay s real t (fibre l e.answer z) (fibre u b z) paid) : Replay s real t l u paid
  | edge {l u paid} {R K : Type} [Fintype R] [Fintype K]
      (e : Exposure Ω R K) (b : Tape A → R × K) (blocked : Finset K)
      (pins : e.Pinned l) (rows : RowSplit u b e.available blocked)
      (busy : blocked.Nonempty) (count : (blocked.card : ℚ) ≤ e.used + 1)
      (depth : e.used + 1 ≤ t) (i : I) (new : i ∉ paid)
      (recorded : ∀ w ∈ u, i ∈ (s.log w).perm ∧
        (s.log w).earlier (s.log w).perm i = e.used)
      (next : ∀ z : R × K, z.2 ∉ blocked → (fibre l e.answer z).Nonempty →
        (fibre u b z).Nonempty →
        Replay s real t (fibre l e.answer z) (fibre u b z) (insert i paid)) :
      Replay s real t l u paid

namespace Replay

def unspent (s : Simulation A O C X M) (t : ℚ) (paid : Finset I) (w : Tape A) : ℚ :=
  ∑ i ∈ univ \ paid, (s.log w).permutation (Numeric.correction t) i

theorem unspent_nonneg (hd : 0 < Numeric.correction t) (paid : Finset I) (w : Tape A) :
    0 ≤ unspent s t paid w := by
  apply sum_nonneg
  intro i _
  unfold History.permutation History.onRead
  split
  · apply div_nonneg _ (mul_nonneg (by norm_num) hd.le)
    apply add_nonneg _ zero_le_one
    exact sum_nonneg fun _ _ => by split <;> norm_num
  · exact le_rfl

theorem spend (paid : Finset I) (w : Tape A) {i : I} (hi : i ∉ paid) :
    unspent s t (insert i paid) w + (s.log w).permutation (Numeric.correction t) i =
      unspent s t paid w := by
  have h : insert i (univ \ insert i paid) = univ \ paid := by
    ext j
    by_cases eq : j = i <;> simp [eq, hi]
  rw [unspent, unspent, ← h, sum_insert (by simp), add_comm]

variable {l : Finset Ω} {u : Finset (Tape A)} {paid : Finset I}

private theorem belongs {Y D : Type} {v : Finset Y} {b : Y → D} {z : D} {w : Y}
    (h : w ∈ fibre v b z) : w ∈ v := (mem_filter.mp h).1

omit [DecidableEq I] [Fintype I] in
private theorem same_loss {x : Ω} {w : Tape A}
    (h : (s.run w).stopped ∨ real x = (s.run w).toTranscript) :
    flag (real x).Bad ≤ (s.run w).loss := by
  by_cases hb : (real x).Bad
  · have hg : (s.run w).stopped ∨ (s.run w).toTranscript.Bad :=
      by
        rcases h with h | eq
        · exact Or.inl h
        · exact Or.inr (by rw [← eq]; exact hb)
    simp only [Trace.loss, flag, ite_eq_left hb, ite_eq_left hg, le_refl]
  · simp only [flag, ite_eq_right hb]
    exact flag_nonneg _

set_option maxHeartbeats 1400000 in
theorem coupled (r : Replay s real t l u paid) (hd : 0 < Numeric.correction t)
    (finish : t ≤ 2^128) (hl : l.Nonempty) (hu : u.Nonempty)
    {cost : Tape A → ℚ} (funds : ∀ w ∈ u, unspent s t paid w ≤ cost w) :
    Coupled (fun x => flag (real x).Bad) (fun w => (s.run w).loss) l u cost := by
  induction r generalizing cost with
  | finish same =>
    exact .leaf (fun x hx w hw => same_loss (same x hx w hw))
      (fun w hw => (unspent_nonneg hd _ w).trans (funds w hw))
  | common a b left right _ ih =>
    refine commonFork (left.flat hl) (right.flat hu)
      (fun w hw => (unspent_nonneg hd _ w).trans (funds w hw)) ?_
    exact fun d h1 h2 => ih d h1 h2 h1 h2 (fun w hw => funds w (belongs hw))
  | unreachable e b pins right _ ih =>
    refine commonFork (e.flat hl pins) (right.flat hu)
      (fun w hw => (unspent_nonneg hd _ w).trans (funds w hw)) ?_
    exact fun d h1 h2 => ih d h1 h2 h1 h2 (fun w hw => funds w (belongs hw))
  | @edge l u paid R K _ _ e b blocked pins rows busy count depth i new recorded _ ih =>
    have small : e.used ≤ (Fintype.card R : ℚ) := by
      rw [e.rates]
      exact (le_add_of_nonneg_right zero_le_one).trans (depth.trans (finish.trans (by decide +kernel)))
    have limit : (Fintype.card R : ℚ) * Fintype.card K * Numeric.correction t ≤ e.available.card := by
      rw [e.size, e.rates, e.caps, Numeric.correction]
      exact correction (by norm_num) (by norm_num) depth
    let fee := (e.used + 1) / ((Fintype.card K : ℚ) * Numeric.correction t)
    have consume (w : Tape A) (hw : w ∈ u) :
        unspent s t (insert i paid) w + fee ≤ cost w := by
      obtain ⟨h1, h2⟩ := recorded w hw
      have eq : fee = (s.log w).permutation (Numeric.correction t) i := by
        rw [History.permutation, History.onRead, ite_eq_left h1, h2, ← e.caps]
      rw [eq, spend paid w new]
      exact funds w hw
    refine permutationFork (e.flat hl pins) (rows.law hu) e.size small busy count hd limit hl ?_ ?_
    · exact fun w hw =>
        (le_add_of_nonneg_left (unspent_nonneg hd (insert i paid) w)).trans (consume w hw)
    · intro z hz h1 h2
      exact ih z hz h1 h2 h1 h2
        (fun w hw => le_sub_iff_add_le.mpr (consume w (belongs hw)))

theorem compare [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Ω] [Nonempty Ω]
    (r : Replay s real t univ univ ∅) (start : 1 ≤ t) (finish : t ≤ 2^128) :
    s.Compare real t := by
  have hd := (Numeric.budget (B := 0) (ξ := 0) start finish (by norm_num) (by norm_num)).1
  apply r.coupled hd finish univ_nonempty univ_nonempty
  intro w _
  simp only [unspent, sdiff_empty, Simulation.price, le_refl]

end Replay
end RationalSwitch.Joint
