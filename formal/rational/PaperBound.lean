import PaperTruth

/-! Use the same history for the parser stop, all local tests, both
gates, and the permutation discrepancy. No new fee is added. -/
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
open scoped RationalSwitch.Clock.Bank
variable {A S : I → Type} [DecidableEq I] [Fintype I]
  [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
  [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)] {spec : Journal.Layout A}
  (pack : Stream.Packing B K k) (n : ℕ) (a : Addresses B F K I l c)
  (ch : Clock.Channels spec S (Stream.Answers B K k l c n a.route)) (t : ℚ)
  (q : Clock.Plan (Stream.Answers B K k l c n a.route) (Batch B F K I O l c))
  (m : Merkle.Machine spec (Clock.journal ch t q)) (codec : Codec B F c)
variable [Algebra B K] [Algebra F K] [Fintype F] [Fintype K]
    (d : HeadCode F K k l) (e : Layout K)

variable [Fintype B]

theorem finite (lo : 1 ≤ t) (hi : t ≤ 2^128)
    (hb : (Fintype.card B : ℚ) = prime k) (hc : m.compact = c) :
    (∑ x, flag (source ch t q (transcript m pack n a ch.vis codec d e) x).Bad) /
        Fintype.card (Prefix.World × Tape S) < 522 / 1000 * t / 2^128 := by
  let led := fun w => frozen m pack n a ch.vis codec ((Clock.journal ch t q).run w) w
  apply Deferred.bound d e ch t q m _ led (format m pack n a ch.vis codec) lo hi hb hc
  · intro w ns
    exact same m pack n a ch.vis codec _ d e w ns
  · intro w _ o h
    exact recorded m pack n a ch.vis codec _ o w h

end RationalSwitch.Paper
