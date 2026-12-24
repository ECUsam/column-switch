import PaperReadout

/-! Appendix G. The costed decoded experiment, with failure of the
offline algorithm in the bad event, uniformly in every normalized
solution of the first linear system. -/
noncomputable section
open Finset Polynomial
open scoped Classical
namespace RationalSwitch.Paper
open Compose Wire Wire.Deferred Snapshot
set_option maxHeartbeats 4800000
set_option maxRecDepth 8200
set_option exponentiation.threshold 2048


open Prefix.Tower Journal.Wire
open scoped RationalSwitch.Prefix.Tower RationalSwitch.Clock.Bank
variable {U O : Type} [DecidableEq U] [Fintype U]
    (k l c : Bool) (n : ℕ)
    (a : Addresses (Profile.Small k) (Base k) (Extension k) (Address U) l c)

variable {H : Type} (t : ℚ)
    (halt : Batch (Profile.Small k) (Base k) (Extension k) (Address U) O l c)
    (pr : Joint.Program (Values k l c n a) H
      (Batch (Profile.Small k) (Base k) (Extension k) (Address U) O l c))
    (iv : Digest) (query : Address U → Merkle.Input)
    (roots : Address U → Bool → Option Digest)
    (D : Fin (headLen l) → CST2.Tensor.Word Bool 14 → Base k)
    (lists : CST2.ListBound (Base k) D (Head.T l) (Head.L l))
    (φ : Extension k ≃+* Extension k) (s : Base k)
    (basis : Fin 6 → Extension k)
    (packing : (Fin 6 → Profile.Small k) ≃ Extension k)
    (α : Fin (Numeric.points c) → Profile.Small k) (inj : Function.Injective α)

theorem experiment (lo : 1 ≤ t) (hi : t ≤ 2^128) :
    let spec := Journal.Wire.layout (extra k l c n a)
    let p := Journal.stopped spec t halt pr
    let m := Profile.machine l c (extra k l c n a) pr halt t iv query roots
    let pack := Stream.frozenPacking k packing
    let v := direct k l c n a
    let codec := canonicalCodec k s α inj
    let d := Profile.code k l D lists φ (algebraMap (Base k) (Extension k) s)
    let e := canonicalLayout basis
    let x := fun w => transcript m pack n a v codec d e (log v p w) (p.run w)
    let b := fun w => frozen m pack n a v codec (p.run w) w
    (∑ w, (flag ((∃ i, m.stop w i) ∨ (x w).Bad ∨
          ∃ o, (x w).accepted o ∧ ¬ offline d e ((b w).opening o)) +
          ∑ i, (Journal.log spec p w).permutation (Numeric.correction t) i)) /
        Fintype.card (Tape (Values k l c n a)) < 522 / 1000 * t / 2^128 := by
  have base := transfer k l c n a t halt pr iv query roots D lists φ s basis packing α inj lo hi
  refine lt_of_le_of_lt ?_ base
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine sum_le_sum fun w _ => add_le_add ?_ le_rfl
  apply show ∀ {P Q : Prop}, (P → Q) → flag P ≤ flag Q from by
    intro P Q h
    by_cases hp : P
    · simp [flag,hp,h hp]
    · simpa [flag,hp] using flag_nonneg Q
  rintro (stop | bad | ⟨o,ha,no⟩)
  · exact .inl stop
  · exact .inr (.inl bad)
  · exact .inr (.inr ⟨o,ha,fun r => no (deterministic _ _ _ _ _ r)⟩)

end RationalSwitch.Paper
