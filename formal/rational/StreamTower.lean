import StreamRoute

/-! Finite, inhabited supplementary labels for the two actual
characteristics. The six-coordinate tower basis remains an input. -/
noncomputable section
open scoped Classical
namespace RationalSwitch.Stream
open Compose Wire Prefix.Tower
open scoped RationalSwitch.Prefix.Tower
set_option exponentiation.threshold 2048
set_option maxRecDepth 6400
set_option maxHeartbeats 2300000

variable (k l c : Bool)

def frozenPacking (basis : (Fin 6 → Profile.Small k) ≃ Extension k) :
    Packing (Profile.Small k) (Extension k) k where
  residue := (ZMod.finEquiv _).toEquiv
  tower := basis

theorem degree_inhabited : Nonempty (Point k (Extension k)) := by
  have eq := Prefix.degree_count (Prefix.modulus k) (Extension k)
    (Prefix.tower_size (base_size k) (extension_size k))
  have lt : Prefix.modulus k ^ 2 + Prefix.modulus k ^ 3 <
      Prefix.modulus k ^ 6 + Prefix.modulus k := by cases k <;> decide +kernel
  apply Fintype.card_pos_iff.mp
  change 0 < Fintype.card (Prefix.DegreeSix (Prefix.modulus k) (Extension k))
  omega

instance padFinite {B K : Type} [Field K] [Fintype B] [Fintype K]
    (n : ℕ) (tag : Option Stage) : Fintype (Pad B K k l c n tag) := by
  cases tag with
  | none => exact inferInstanceAs (Fintype Unit)
  | some st => cases st <;> simp only [Pad,Label] <;> infer_instance

def zeros (K : Type) [Zero K] : (m : ℕ) → CST2.Tensor.Word K m
  | 0 => ()
  | m+1 => (0,zeros K m)

instance padInhabited (n : ℕ) (tag : Option Stage) :
    Nonempty (Pad (Profile.Small k) (Extension k) k l c n tag) := by
  let a := (zeros (Extension k) 5, zeros (Extension k) 14)
  let _ : Nonempty (Pair (Extension k)) := ⟨(a,a)⟩
  let _ : Nonempty (Point k (Extension k)) := degree_inhabited k
  let _ : NeZero (headLen l) := ⟨by cases l <;> decide⟩
  let _ : NeZero (Numeric.points c) := ⟨by cases c <;> decide⟩
  cases tag with
  | none => exact ⟨()⟩
  | some st =>
    cases st <;> simp only [Pad,Label] <;> infer_instance

end RationalSwitch.Stream