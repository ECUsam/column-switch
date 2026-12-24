import PrefixProgram

/-! Replay is constructed by structural induction on one adaptive policy.
Both tape restrictions, the orientation, occupancy and the permutation
budget follow from the public history. Repeating a query in either
direction does not consume another seed or incur a second charge. -/
open Finset
open scoped Classical
noncomputable section
namespace RationalSwitch.Prefix
open Joint Compose

variable {I Ω Z O C X M : Type} {A : I → Type}
    {s : Simulation A O C X M} {real : Ω → Receipt O C X M}
    {trueView : Ω ≃ World × Z} {simView : Tape A ≃ Z × Coins}
    {l : Finset Ω} {u : Finset (Tape A)} {g : Graph} {z : Z}
    {d : Bool} {i : I} {x : Point} {next : Point → Policy I (Receipt O C X M)}
    {t : ℚ} {paid : Finset I}

theorem affordable (o : Observes s real trueView simView l u g (.ask i d x next))
    (fresh : freeQuery (edges g d) x) (w : Tape A) (hw : w ∈ u)
    (v : (s.log w).Valid t) (hi : t ≤ 2^128) : g.length < 2^128 := by
  obtain ⟨mem,eq⟩ := o.record fresh w hw
  have le := (within (s.log w) v mem).trans hi
  rw [eq] at le
  have lt : (g.length : ℚ) < 2^128 := (lt_add_of_pos_right _ zero_lt_one).trans_le le
  exact_mod_cast lt

def paidBefore (s : Simulation A O C X M) (u : Finset (Tape A))
    (g : Graph) (paid : Finset I) : Prop :=
  ∀ w ∈ u, ∀ j ∈ paid, (s.log w).earlier (s.log w).perm j < (g.length : ℚ)

set_option maxRecDepth 6000
set_option exponentiation.threshold 4096

theorem stable (openCoins : Free simView u g.length) (bound : g.length < 2^128)
    (y : Point) : Free simView (fibre u (fun w => step g d x (simView w).2) y)
      (g.length+1) := by
  let j : Tick := ⟨g.length, bound⟩
  by_cases h : charged g d x
  · simp only [step, dite_eq_left bound, ite_eq_left h]
    exact Free.next (j := j) openCoins (draw (available g d) (blocked g)) y
  · simp only [step, dite_eq_left bound, ite_eq_right h]
    exact Free.next (j := j) openCoins (spare (available g d)) y

theorem reachable (openCoins : Free simView u g.length) (bound : g.length < 2^128)
    (h : charged g d x) :
    RowSplit u (fun w => step g d x (simView w).2) (available g d) (blocked g) := by
  simp only [step, dite_eq_left bound, ite_eq_left h]
  exact Free.rowSplit (j := ⟨g.length,bound⟩) openCoins (filled bound d)

theorem isolated (openCoins : Free simView u g.length) (bound : g.length < 2^128)
    (h : ¬ charged g d x) :
    Split u (fun w => step g d x (simView w).2) (available g d) := by
  simp only [step, dite_eq_left bound, ite_eq_right h]
  exact Free.spareSplit (j := ⟨g.length,bound⟩) openCoins (nonempty bound d)

variable [DecidableEq I]

set_option maxHeartbeats 2000000 in
theorem replayAt (valid : ∀ w, (s.log w).Valid t) (hi : t ≤ 2^128)
    (p : Policy I (Receipt O C X M))
    (o : Observes s real trueView simView l u g p)
    (fixed : Fixed trueView z g l) (openCoins : Free simView u g.length)
    (once : g.Nodup) (hl : l.Nonempty) (hu : u.Nonempty)
    (prev : paidBefore s u g paid) : Replay s real t l u paid := by
  induction p generalizing g l u paid with
  | done out =>
    apply Replay.finish
    intro a ha w hw
    rw [o.1 a ha]
    exact (o.2 w hw).1
  | ask i d x next ih =>
    by_cases fresh : freeQuery (edges g d) x
    · have pin := fixed.pinned fresh
      let e := expose trueView z g d x fresh
      have size := ordered_count e pin hl g once d (by
        dsimp only [e, expose, edges]
        congr 2 <;> exact Subsingleton.elim _ _)
      obtain ⟨w, hw⟩ := hu
      have small := affordable o fresh w hw (valid w) hi
      have record : ∀ v ∈ u, i ∈ (s.log v).perm ∧
          (s.log v).earlier (s.log v).perm i = e.used := by
        rw [size]
        exact o.record fresh
      have new : i ∉ paid := fun hm =>
        (ne_of_lt (prev w hw i hm)) (o.record fresh w hw).2
      by_cases h : charged g d x
      · refine Replay.orderedEdge e (fun v => step g d x (simView v).2) (0:Cap)
          hl ⟨w,hw⟩ pin g once d (by
            dsimp only [e, expose, edges]
            congr 2 <;> exact Subsingleton.elim _ _) (reachable openCoins small h)
          i new (fun v _ => valid v) record ?_
        intro y _ ha hb
        refine ih y (o.more fresh y) (fixed.more fresh y)
          (stable openCoins small y) (fresh_cons once fresh y) ha hb ?_
        intro v hv j hj
        have hh := (fibre_member.mp hv).1
        rw [List.length_cons, Nat.cast_add, Nat.cast_one]
        rcases mem_insert.mp hj with rfl | hin
        · rw [(o.record fresh v hh).2]
          exact lt_add_of_pos_right _ zero_lt_one
        · exact (prev v hh j hin).trans (lt_add_of_pos_right _ zero_lt_one)
      · refine Replay.unreachable e (fun v => step g d x (simView v).2)
          pin (isolated openCoins small h) ?_
        intro y ha hb
        refine ih y (o.more fresh y) (fixed.more fresh y)
          (stable openCoins small y) (fresh_cons once fresh y) ha hb ?_
        intro v hv j hj
        rw [List.length_cons,Nat.cast_add,Nat.cast_one]
        exact (prev v (fibre_member.mp hv).1 j hj).trans (lt_add_of_pos_right _ zero_lt_one)
    · exact ih _ (o.repeated fixed fresh) fixed openCoins once hl hu prev

end RationalSwitch.Prefix
