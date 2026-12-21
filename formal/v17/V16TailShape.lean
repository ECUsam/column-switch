import V16TailWords

/-! Count requests in the continuation, rather than assigning fixed
positions to random words. A rejection stays at the same limb request. -/
open scoped Classical
noncomputable section
namespace CST2.V16TailShape
open LimbSampling LimbWords LimbProduct V16TailWords
set_option maxHeartbeats 2600000
set_option maxRecDepth 6400

variable {p b : ℕ} (hp : p = 2013265921 ∨ p = 2130706433) (hb : b ≤ 32)
  {X F : Type} [Fintype F] (e : Fin p × Fin p ≃ F)

inductive Shape : ℕ → ℕ → Program Word X → Prop
  | done (x : X) : Shape 0 0 (.done x)
  | idx {d l : ℕ} {next : Fin (2^b) → Program Word X}
      (sub : ∀ i, Shape d l (next i)) : Shape (d+1) l (.ask (dyadic hb) next)
  | trial {d l : ℕ} {next : Fin p → Program Word X}
      (sub : ∀ i, Shape d l (next i)) : Shape d (l+1) (.ask (limb hp) next)

def tap : Schedule Word (Fin (2^b) × F) :=
  pair (one (dyadic hb)) (reindex (pair (one (limb hp)) (one (limb hp))) e)

theorem remaining (d : ℕ) (c : (Fin d → Fin (2^b) × F) → Program Word X)
    (h : ∀ z, Shape hp hb 0 0 (c z)) :
    Shape hp hb d (2*d) ((batch (tap hp hb e) d).emit c) := by
  induction d with
  | zero => exact h Fin.elim0
  | succ d ih =>
    rw [Nat.mul_succ]
    apply Shape.idx
    intro i
    apply Shape.trial
    intro x
    apply Shape.trial
    intro y
    apply ih
    intro z
    apply h

theorem row (d : ℕ) :
    Shape hp hb d (2*d) (program (schedule hp hb e d)) :=
  remaining hp hb e d (fun t => Program.done (columns t)) (fun _ => Shape.done _)

end CST2.V16TailShape
