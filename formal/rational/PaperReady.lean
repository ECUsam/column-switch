import PaperCharge

/-! Readiness of the deterministic offline extraction steps is covered by
the very same first-read faults that pay for the common parent. The
integral below keeps the full permutation reserve and charges each
address once even when several failure conditions hold. -/
noncomputable section
open Finset Polynomial
open scoped Classical
namespace RationalSwitch.Paper
open Compose Wire Wire.Deferred Snapshot
set_option maxHeartbeats 4800000
set_option maxRecDepth 8200
set_option exponentiation.threshold 2048


section
variable {I O C X M : Type} (q : Trace I O C X M)

def Ready (o : O) : Prop :=
  q.A ≤ (q.jointSupport o).card ∧ q.represented o ∧ q.target o ∧
    q.T ≤ (q.exactHead o).card ∧ q.lifted o

theorem readyBack {n : ℕ} {claim : ℕ → Prop} (terminal : claim n)
    (step : ∀ i : Fin n, ¬ (claim (i.val + 1) ∧ ¬ claim i.val)) : claim 0 := by
  induction n with
  | zero => exact terminal
  | succ n ih =>
    exact ih (by_contra fun h => step ⟨n, Nat.lt_succ_self n⟩ ⟨terminal,h⟩)
      (fun i => step (Fin.castSucc i))

theorem ready (v : q.Checks) (clean : ∀ i, ¬ q.fault i) (o : O) (ha : q.accepted o) :
    Ready q o := by
  have ok (s : Stage) : ¬ q.failure o s := fun h =>
    clean (q.key o s) ⟨o,s,rfl,v.testedAll o ha s,h⟩
  have joint : q.A ≤ (q.jointSupport o).card :=
    le_of_not_gt fun h => ok .tail ⟨v.tail o ha,h⟩
  have large := joint.trans (card_le_card (v.both o ha))
  have rep : q.represented o := by_contra fun h => ok .multiplier ⟨large,h⟩
  have link : q.linked o := by_contra fun h => ok .link ⟨rep,joint,h⟩
  have last := readyBack (v.terminal o ha) (fun i => ok (.last i))
  have first := readyBack (v.splice o ha link last) (fun i => ok (.first i))
  have eqn := v.expand o ha first
  have good : q.target o ∧ q.headHits o := by_contra fun h => ok .head ⟨eqn,.inl h⟩
  have full : q.T ≤ (q.exactHead o).card :=
    le_of_not_gt fun h => ok .head ⟨eqn,.inr ⟨good.2,h⟩⟩
  have valid : q.anchorValid o := by_contra fun h => ok .anchor (.inl h)
  have projected : q.lifted o ∧ q.contractions o :=
    by_contra fun h => ok .projection ⟨valid,full,good.1,h⟩
  exact ⟨joint,rep,good.1,full,projected.1⟩

def readyLoss := flag (q.stopped ∨ q.toTranscript.Bad ∨ ∃ o, q.accepted o ∧ ¬ Ready q o)

theorem readyLocal [Fintype I] (v : ¬ q.stopped → q.Checks) :
    readyLoss q ≤ (∑ i, flag (q.stop i)) + ∑ i, flag (q.fault i) := by
  have ht : 0 ≤ ∑ i, flag (q.stop i) := sum_nonneg fun _ _ => flag_nonneg _
  have hk : 0 ≤ ∑ i, flag (q.fault i) := sum_nonneg fun _ _ => flag_nonneg _
  by_cases stop : q.stopped
  · exact (flag_le_one _).trans (le_add_of_le_of_nonneg (flag_union q.stop stop) hk)
  by_cases fail : ∃ i, q.fault i
  · exact (flag_le_one _).trans (le_add_of_nonneg_of_le ht (flag_union q.fault fail))
  have clean := not_exists.mp fail
  have noBad := q.common_parent (v stop) clean
  have good : ¬ ∃ o, q.accepted o ∧ ¬ Ready q o := by
    rintro ⟨o,ha,h⟩
    exact h (ready q (v stop) clean o ha)
  unfold readyLoss flag
  rw [ite_eq_right (not_or.mpr ⟨stop,not_or.mpr ⟨noBad,good⟩⟩)]
  exact add_nonneg ht hk

variable {A : I → Type} [DecidableEq I] [Fintype I] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
variable {t B β : ℚ} {η : Bool → ℚ} (s : Simulation A O C X M)

theorem readyCost (r : Rates t B β η) (o : s.Oracle t B η) (k : s.Tests β η) :
    (∑ w, (readyLoss (s.run w) + s.price t w)) / Fintype.card (Tape A) <
      522 / 1000 * t / 2^128 := by
  have ht : 0 < (Fintype.card (Tape A) : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_lt_iff₀ ht, mul_comm]
  refine lt_of_le_of_lt (b := ∑ w, (s.log w).debit t B β η) ?_ ?_
  · have loc := sum_le_sum (s := (univ : Finset (Tape A)))
      (fun w _ => readyLocal (s.run w) (o.checks w))
    have pay := sum_le_sum (s := (univ : Finset (Tape A)))
      (fun w _ => (s.log w).reassign (o.valid w) β r.tests)
    unfold Simulation.Tests at k
    simp only [History.debit, Simulation.price, sum_add_distrib] at loc pay ⊢
    rw [← add_assoc, add_comm _ (∑ w, ∑ i, (s.log w).tree B i)]
    exact add_le_add (loc.trans (add_le_add o.freeze.integrate
      (k.integrate.trans (pay.trans (add_le_add (add_le_add (add_le_add le_rfl
        o.work.integrate) o.repeatGate.integrate) o.guessed.integrate))))) le_rfl
  · have strict := sum_lt_sum_of_nonempty (s := (univ : Finset (Tape A))) univ_nonempty
      (fun w _ => (s.log w).path (o.valid w) r)
    simpa only [sum_const, nsmul_eq_mul, card_univ] using strict
end

variable {B F K I O : Type} [Field B] [Field F] [Field K] {k l c : Bool}

open Numeric
variable {A : I → Type} [DecidableEq I] [Fintype I]
  [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] {spec : Journal.Layout A}
  {H : Type} (t : ℚ) (halt : Batch B F K I O l c)
  (pr : Joint.Program A H (Batch B F K I O l c))
  (m : Merkle.Machine spec (Journal.stopped spec t halt pr))
  (pack : Stream.Packing B K k) (n : ℕ) (a : Addresses B F K I l c)
  (v : Visible spec (Stream.Answers B K k l c n a.route)) (codec : Codec B F c)
variable [Algebra B K] [Algebra F K] [Fintype F] [Fintype K]
    (d : HeadCode F K k l) (e : Layout K)

variable [Fintype B]

theorem readyReserve (lo : 1 ≤ t) (hi : t ≤ 2^128)
    (hb : (Fintype.card B : ℚ) = prime k) (hc : m.compact = c) :
    let p := Journal.stopped spec t halt pr
    (∑ w, (flag ((∃ i, m.stop w i) ∨
        (transcript m pack n a v codec d e (log v p w) (p.run w)).Bad ∨
        ∃ o, (transcript m pack n a v codec d e (log v p w) (p.run w)).accepted o ∧
          ¬ Ready (trace d e (frozen m pack n a v codec (p.run w) w) (m.stop w)) o) +
        ∑ i, (Journal.log spec p w).permutation (correction t) i)) /
        Fintype.card (Tape A) < 522 / 1000 * t / 2^128 := by
  let p := Journal.stopped spec t halt pr
  let ledger := fun w => frozen m pack n a v codec (p.run w) w
  let b := fun w => stoppedBook (ledger w) (m.stop w)
  let s := simulation d e spec p b m.stop
  have complete : Complete v (format m pack n a v codec) p b := by
    intro w o
    by_cases bad : ∃ i, m.stop w i
    · simp [b,stoppedBook,bad]
    · unfold b
      rw [stoppedBook,ite_eq_right bad]
      exact recorded m pack n a v codec (p.run w) o w
  have ht : 0 ≤ t := le_trans zero_le_one lo
  have hv := Journal.stopped_valid spec t halt pr ht
  have pg := Journal.stopped_gates spec t halt pr ht
  obtain ⟨work,rep,guess⟩ := pg.fibres (Numeric.fees k l c).1
  have hc' := m.parses s c hc (fun _ => rfl) (fun _ _ => Iff.rfl)
  have oracle : s.Oracle t (bases c) (eta k l c) :=
    ⟨hv,fun w _ => checks d e (b w) (m.stop w),
      m.parser.freeze s (Fintype.card_fin _) hc',work,rep,guess⟩
  have tests := evidence d e v (format m pack n a v codec) p b m.stop hb complete
  have cost := readyCost s (rates k l c lo hi) oracle tests.profile.tests
  have point (w : Tape A) : flag ((∃ i, m.stop w i) ∨
      (transcript m pack n a v codec d e (log v p w) (p.run w)).Bad ∨
      ∃ o, (transcript m pack n a v codec d e (log v p w) (p.run w)).accepted o ∧
        ¬ Ready (trace d e (ledger w) (m.stop w)) o) = readyLoss (s.run w) := by
    change _ = flag ((∃ i, m.stop w i) ∨ (output d e (b w)).Bad ∨
      ∃ o, (output d e (b w)).accepted o ∧ ¬ Ready (trace d e (b w) (m.stop w)) o)
    by_cases bad : ∃ i, m.stop w i
    · simp only [bad,true_or]
    unfold b
    rw [stoppedBook,ite_eq_right bad,same m pack n a v codec _ d e w (not_exists.mp bad)]
  change (∑ w, (flag ((∃ i, m.stop w i) ∨
      (transcript m pack n a v codec d e (log v p w) (p.run w)).Bad ∨
      ∃ o, (transcript m pack n a v codec d e (log v p w) (p.run w)).accepted o ∧
        ¬ Ready (trace d e (ledger w) (m.stop w)) o) + s.price t w)) /
        Fintype.card (Tape A) < _
  simp_rw [point]
  exact cost

end RationalSwitch.Paper
