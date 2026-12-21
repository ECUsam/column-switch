import GeneratedRates

/-! Explicit mathematical rejection samplers for the two product
spaces. The tables are visited head first, then middle, then last.
Within each table the order is row, tensor address, coefficient.
The two mask widths below give possible schedules, without specifying
a serializer, field basis, or any implementation's byte layout. -/
open scoped Classical
noncomputable section
namespace CST2.GeneratedSchedule
open Tensor GeneratedSetup LimbProduct LimbWords LimbSampling ProductAverage
set_option maxHeartbeats 4200000
set_option maxRecDepth 11000

variable {W X : Type} [Fintype W] [Fintype X]

/-- The all-false mask numbers tensor addresses in ordinary binary order. -/
def blocks (s : Schedule W X) (n : ℕ) : Schedule W (Word Bool n → X) :=
  reindex (batch s (2^n)) (Equiv.arrowCongr
    (Equiv.ofBijective _ (TensorOrder.permutation (ExposureMatrix.clear n))).symm
    (Equiv.refl X))

def rows (s : Schedule W X) (m n : ℕ) : Schedule W (Fin m → Word Bool n → X) :=
  batch (blocks s n) m

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p : ℕ}

def dense (s : Schedule W F) : Schedule W (World F .dense) :=
  let t := batch s 16
  pair (rows t 64 10) (pair (rows t 256 7) (rows t 512 4))

def swift (s : Schedule W Fˣ) : Schedule W (World F .swift) :=
  pair (rows s 32 11) (pair (rows s 128 8) (rows s 256 5))

theorem bounds31 (hp : GeneratedSetup.Prime p) : 0 < p ∧ p ≤ 2^31 := by
  rcases hp with rfl|rfl <;> decide

theorem bounds62 (hp : GeneratedSetup.Prime p) : 0 < p^2-1 ∧ p^2-1 ≤ 2^62 := by
  rcases hp with rfl|rfl <;> decide

/-- Each coordinate uses its own low-31-bit rule on fresh 32-bit
words. Rejection retries that coordinate before the next one starts. -/
def element31 (hp : GeneratedSetup.Prime p) (e : Fin p × Fin p ≃ F) :
    Schedule (Fin (2^32)) F :=
  let limb := one (masked (show 31 ≤ 32 by decide) (bounds31 hp).1 (bounds31 hp).2)
  reindex (pair limb limb) e

def dense31 (hp : GeneratedSetup.Prime p) (e : Fin p × Fin p ≃ F) :
    Schedule (Fin (2^32)) (World F .dense) :=
  dense (element31 hp e)

/-- One possibility for Swift: number the units, then draw one
low-62-bit index per attempt from a fresh uniform 64-bit word. -/
def unit62 (hp : GeneratedSetup.Prime p) (e : Fin (p^2-1) ≃ Fˣ) :
    Schedule (Fin (2^64)) Fˣ :=
  reindex (one (masked (show 62 ≤ 64 by decide) (bounds62 hp).1 (bounds62 hp).2)) e

def swift62 (hp : GeneratedSetup.Prime p) (e : Fin (p^2-1) ≃ Fˣ) :
    Schedule (Fin (2^64)) (World F .swift) :=
  swift (unit62 hp e)

def coordinates (q : Fintype.card F = p^2) : Fin p × Fin p ≃ F :=
  Fintype.equivOfCardEq (by rw [Fintype.card_prod,Fintype.card_fin,q,pow_two])

def units (q : Fintype.card F = p^2) : Fin (p^2-1) ≃ Fˣ :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_units,q])

omit [Field F] [DecidableEq F] in
theorem field_size (e : Fin p × Fin p ≃ F) : Fintype.card F = p^2 := by
  rw [← Fintype.card_congr e,Fintype.card_prod,Fintype.card_fin,pow_two]

theorem unit_size (hp : GeneratedSetup.Prime p) (e : Fin (p^2-1) ≃ Fˣ) :
    Fintype.card F = p^2 := by
  have h := Fintype.card_congr e
  rw [Fintype.card_fin,Fintype.card_units] at h
  have h₁ := (bounds62 hp).1
  omega

variable [CharP F p]

theorem dense31_stopped (hp : GeneratedSetup.Prime p) (e : Fin p × Fin p ≃ F) (n : ℕ) :
    prob (fun v : Fin n → Fin (2^32) => ∃ k, ∃ hk : k ≤ n, ∃ x,
      run k (program (dense31 hp e)) (LimbCutoff.take hk v) = some x ∧
        GeneratedRates.bad F p .dense x) ≤ 3/(2:ℚ)^164 :=
  GeneratedRates.stopped F p hp (field_size e) .dense (dense31 hp e) n

theorem swift62_stopped (hp : GeneratedSetup.Prime p) (e : Fin (p^2-1) ≃ Fˣ) (n : ℕ) :
    prob (fun v : Fin n → Fin (2^64) => ∃ k, ∃ hk : k ≤ n, ∃ x,
      run k (program (swift62 hp e)) (LimbCutoff.take hk v) = some x ∧
        GeneratedRates.bad F p .swift x) ≤ 3/(2:ℚ)^165 :=
  GeneratedRates.stopped F p hp (unit_size hp e) .swift (swift62 hp e) n

end CST2.GeneratedSchedule
#print axioms CST2.GeneratedSchedule.bounds31
#print axioms CST2.GeneratedSchedule.bounds62
#print axioms CST2.GeneratedSchedule.field_size
#print axioms CST2.GeneratedSchedule.unit_size
#print axioms CST2.GeneratedSchedule.dense31_stopped
#print axioms CST2.GeneratedSchedule.swift62_stopped
