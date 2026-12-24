import PaperTruth

/-! Interface for Appendix C.1. A single semantic program consumes an
independent tape per address. On first reaching a key it may consult its
entire finite stream. Subsequent permutation edges are still paid. The
conclusion reserves the full forward/inverse coupling charge, even when
the key's continuation blocks are supplied by the paper simulator. -/
noncomputable section
open Finset Polynomial
open scoped Classical
namespace RationalSwitch.Paper
open Compose Wire Wire.Deferred Snapshot
set_option maxHeartbeats 4800000
set_option maxRecDepth 8200
set_option exponentiation.threshold 2048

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

theorem reserve (lo : 1 ≤ t) (hi : t ≤ 2^128)
    (hb : (Fintype.card B : ℚ) = prime k) (hc : m.compact = c) :
    let p := Journal.stopped spec t halt pr
    (∑ w, (flag ((∃ i, m.stop w i) ∨
        (transcript m pack n a v codec d e (log v p w) (p.run w)).Bad) +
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
  have cost := s.simulated (rates k l c lo hi) oracle tests.profile.tests
  have point (w : Tape A) : flag ((∃ i, m.stop w i) ∨
      (transcript m pack n a v codec d e (log v p w) (p.run w)).Bad) = (s.run w).loss := by
    change _ = flag ((∃ i, m.stop w i) ∨ (output d e (b w)).Bad)
    by_cases bad : ∃ i, m.stop w i
    · simp only [bad,true_or]
    unfold b
    rw [stoppedBook,ite_eq_right bad,same m pack n a v codec _ d e w (not_exists.mp bad)]
  change (∑ w, (flag ((∃ i, m.stop w i) ∨
        (transcript m pack n a v codec d e (log v p w) (p.run w)).Bad) + s.price t w)) /
        Fintype.card (Tape A) < _
  simp_rw [point]
  exact cost

end RationalSwitch.Paper
