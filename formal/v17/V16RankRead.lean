import V16RankComplete

/-! Total decoding for the two raw word arrays. A row uses its 126-word
block, with a zero row as a deterministic value outside completion.
No entry is removed, even on that branch. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.V16RankRead
open DualRegister V16Parse V16RankTapes V16RankComplete V16TailWords V16Rank V16Tail
set_option maxHeartbeats 3600000
set_option maxRecDepth 20000

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {p k n d b : ℕ} (e : Fin p × Fin p ≃ F)

/-- The extension linear map evaluates the same taps, in physical order,
on the extension message itself. The tap coefficients remain in F. -/
theorem eval (order : Fin k ≃ Tensor.Word Bool b)
    (a : Fin n → F) (t : Tape F n d) (i : Fin n) (x : HonestRun.Vec K b) :
    lift K order (matrix k a t) i x =
      ∑ r, MotherRoot.row (algebraMap F K (a ((t i).1 r))) (x ∘ order) *
        algebraMap F K ((t i).2 r) := by
  rw [V16Rank.row]
  simp only [matrix,MotherRoot.row,Function.comp_apply,map_sum,map_mul,map_pow,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun r _ => sum_congr rfl fun j _ => by rw [mul_assoc,mul_comm]

variable [Fintype F]

def sample (hp : p = 2013265921 ∨ p = 2130706433) (hb : b ≤ 32)
    (e : Fin p × Fin p ≃ F) (d : ℕ) (u : Block (2^b)) : Tape F (2^b) d :=
  fun i => (read hp hb e d (u i)).getD (0,0)

theorem done (hp : p = 2013265921 ∨ p = 2130706433) (hb : b ≤ 32)
    (e : Fin p × Fin p ≃ F) (d : ℕ) (u : Block (2^b))
    (h : ¬ ∃ i, read hp hb e d (u i) = none) :
    complete hp hb e u (sample hp hb e d u) := by
  intro i
  unfold sample
  cases he : read hp hb e d (u i) with
  | none => exact (h ⟨i,he⟩).elim
  | some _ => rfl

variable {Spec Ω : Type} [Fintype K] [Fintype Ω] {t : ℕ}

def long (c : Config Spec F K p) (e : Fin p × Fin p ≃ F) (s : Blocks Ω) (w : Ω) : Prop :=
  (∃ i, read c.prime (show 15 ≤ 32 by decide) e 19 (s.first w i) = none) ∨
  (∃ i, read c.prime (show 13 ≤ 32 by decide) e 15 (s.second w i) = none)

def input (c : Config Spec F K p) (e : Fin p × Fin p ≃ F) (s : Blocks Ω)
    (h : Ω → Streams K) (entries : Ω → List (Wire F K t))
    (extras : Ω → Fin t → List Prop) (w : Ω) : Input c t where
  d₁ := lift K (bits 11) (matrix 2048 (points F p 2 32768)
    (sample c.prime (show 15 ≤ 32 by decide) e 19 (s.first w)))
  d₂ := lift K (bits 8) (matrix 256 (points F p 8 8192)
    (sample c.prime (show 13 ≤ 32 by decide) e 15 (s.second w)))
  coords₂ := bits 11
  h := h w
  entries := entries w
  extras := extras w

theorem fits (c : Config Spec F K p) (e : Fin p × Fin p ≃ F) (s : Blocks Ω)
    (h : Ω → Streams K) (entries : Ω → List (Wire F K t))
    (extras : Ω → Fin t → List Prop) (w : Ω) (hs : ¬ long c e s w) :
    Fits e s (input c e s h entries extras) w :=
  ⟨_,_,done c.prime (show 15 ≤ 32 by decide) e 19 (s.first w) (fun z => hs (.inl z)),
    done c.prime (show 13 ≤ 32 by decide) e 15 (s.second w) (fun z => hs (.inr z)),rfl,rfl⟩

end CST2.V16RankRead
