import Batch28
import OldSample
import DrawLaw

/-! Appendix A.2 on the full independent tape. The seed is fixed before
the batch draw. The set of agreeing leaves may depend on this seed only.
Once the sample is known, every residual, the old scalar error and every
shift may depend on it as well. -/
open scoped Classical
noncomputable section
namespace CST2.BatchLaw
open DrawLaw Filtration

abbrev Batch (E I : Type) (n s : ℕ) := (Fin s → Fin n) × E × (I → E)

structure Data (E Z I : Type) (n s : ℕ) where
  G : Z → Finset (Fin n)
  e : Z → (Fin s → Fin n) → E
  z : Z → (Fin s → Fin n) → Fin 27 → E
  v : Z → (Fin s → Fin n) → Fin 27 → E
  a : Z → (Fin s → Fin n) → E
  u : Z → (Fin s → Fin n) → I → E

variable {E Z I : Type} {n s : ℕ} (d : Data E Z I n s)

def sample (T : ℕ) (w : Tape Z (Batch E I n s) E) : Prop :=
  (d.G w.1).card < T ∧ ∀ i, w.2.1.1 i ∈ d.G w.1

variable [Field E] [Fintype I]

def cancelAt (t : Z) (b : Batch E I n s) : Prop :=
  (d.e t b.1 ≠ 0 ∨ d.v t b.1 ≠ 0 ∨ d.a t b.1 ≠ 0 ∨ d.u t b.1 ≠ 0) ∧
    Batch28.error (d.e t b.1) (d.z t b.1) (d.v t b.1) (d.a t b.1) (d.u t b.1) b.2 = 0

def cancel (w : Tape Z (Batch E I n s) E) : Prop := cancelAt d w.1 w.2.1

variable [Fintype E] [Fintype Z]

theorem sample_le (T : ℕ) (hn : 0 < n) (w : Tape Z (Batch E I n s) E) :
    avg (hist Z (Batch E I n s) E 1) (ind (sample d T)) w ≤ (((T-1:ℕ):ℚ)/n)^s :=
  (avg1 (fun t (b : Batch E I n s) => (d.G t).card < T ∧ ∀ i, b.1 i ∈ d.G t) w).trans_le
    (OldSample.with_tape (E × (I → E)) T s (d.G w.1) hn)

theorem cancel_le (hn : 0 < n) (w : Tape Z (Batch E I n s) E) :
    avg (hist Z (Batch E I n s) E 1) (ind (cancel d)) w ≤ 28 / (Fintype.card E : ℚ) := by
  let _ : Nonempty (Fin s → Fin n) := ⟨fun _ => ⟨0,hn⟩⟩
  exact (avg1 (cancelAt d) w).trans_le
    (Batch28.sampled (d.e w.1) (d.z w.1) (d.v w.1) (d.a w.1) (d.u w.1))

end CST2.BatchLaw
#print axioms CST2.BatchLaw.sample_le
#print axioms CST2.BatchLaw.cancel_le
