import HybridDKTHead

/-! The joint two-anchor fee at the original 108-draw threshold. The
declared list size is only an analysis input. A smaller scalar bound
can be substituted without changing the wire or resampling a table. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.HybridDKTFee
open Tensor MotherAnchor MotherTable Coordinates CST2.Bind HybridDKT
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

inductive Method where
  | paper
  | shifted

def cap : Method → ℕ
  | .paper => 8999889007802
  | .shifted => 162578044189

/-- Upper bound in billionths on 2^128 times the joint probability. -/
def charge : Method → ℕ
  | .paper => 97600
  | .shifted => 7281

def fits (q Q : ℕ) (s : Method) : Prop :=
  let c := q - (65536-30920)
  let L := cap s
  let J := q*L/c
  let m := 2^40
  let u := c^3 * (Q^2*m*(m-1)*(m-65536))
  let t := (5+14)^2*J.choose 2*m*(m-1)*(m-65536)*c^3 + 14^2*(q^2*L)^3
  let v := c*q^4*Q*Q
  let r := (2*J+m)*c*q^4*Q + L*q*Q^2 + 2*L*q^6
  t < u ∧ 10^9*2^128*(t*v+r*u) < charge s*(u*v)

theorem arithmetic (s : Method) {p : ℕ} (hp : p = 2013265921 ∨ p = 2130706433) :
    fits (p^2) ((p^2)^3) s := by
  rcases hp with rfl | rfl <;> cases s <;>
    simp only [fits, Nat.choose_two_right] <;> decide +kernel

theorem transfer {den num bad total b : ℕ} (ht : 0 < total)
    (hn : 10^9*2^128*num < b*den) (h : den*bad ≤ num*total) :
    10^9*2^128*bad < b*total := by
  refine lt_of_not_ge (fun hx => ?_)
  apply (not_lt_of_ge (Nat.mul_le_mul_left den hx))
  calc
    _ = 10^9*2^128*(den*bad) := by ac_rfl
    _ ≤ 10^9*2^128*(num*total) := Nat.mul_le_mul_left _ h
    _ = 10^9*2^128*num*total := by ac_rfl
    _ < b*den*total := Nat.mul_lt_mul_of_pos_right hn ht
    _ = _ := by ac_rfl

variable {F I K C : Type} [Field F] [Fintype F] [Fintype I]
  [Field K] [Algebra F K] [Fintype K] [Fintype C]
  {p : ℕ} [CharP F p]

/-- Both choices use exactly the same evaluation domain, threshold and
concurrency cutoff. In particular, the shifted bound affects the proof
only and is valid at the original threshold 30920. -/
theorem joint (s : Method) (h : Scalar F 65536 16384 30920 (cap s))
    (hp : p = 2013265921 ∨ p = 2130706433)
    (e : Fin 16384 ≃ Word Bool 14) (slot : I ↪ Fin 65536)
    (hf : Fintype.card F = p^2) (hk : Fintype.card K = Fintype.card F ^ 3)
    (Y : I → Word Bool 5 → F)
    (q₀ : Pair K 5 14 → Claim F K 5 14)
    (claims : Pair K 5 14 → C → Claim F K 5 14)
    (i j : Pair K 5 14 → C)
    (val val' : Pair K 5 14 → Word Bool 5 → K)
    (hi : ∀ z, claims z (i z) = query F (chi 14 z.1.2) (val z))
    (hj : ∀ z, claims z (j z) = query F (chi 14 z.2.2) (val' z)) :
    (∃ z, Valid K (matrix F hp e slot) Y 30920 (2^40) z) ∧
    10^9*2^128 * (jointBad (Valid K (matrix F hp e slot) Y 30920 (2^40))
      (fun z => sampleFailures (matrix F hp e slot) Y 30920 (q₀ z) (claims z))).card <
        charge s*Fintype.card ((Pair K 5 14) × Head.Draw K C 5) := by
  have hq : cap s < Fintype.card F := by
    rw [hf]
    rcases hp with rfl | rfl <;> cases s <;> decide +kernel
  have hc : 65536 - 30920 < Fintype.card F := by
    rw [hf]
    rcases hp with rfl | rfl <;> decide +kernel
  have check : fits (Fintype.card F) (Fintype.card K) s := by
    rw [hk,hf]
    exact arithmetic s hp
  have hn := (Fintype.card_le_of_injective _ slot.injective).trans_eq (Fintype.card_fin _)
  have hL := list_on_slots h (by decide +kernel) e (points F hp) slot
  have ht : 2 ≤ (65536 : ℕ) := by decide +kernel
  refine ⟨exists_pair K hL hq hn hc ht Y check.1,
    transfer ?_ check.2 (MotherJoint.adaptive_anchor (m := 2^40)
      hL hq hn hc ht hk Y q₀ claims i j val val' hi hj)⟩
  simp only [Pair, Draw, Fintype.card_prod, word_card]
  have hK : 0 < Fintype.card K := Fintype.card_pos
  have g := Nat.mul_pos (pow_pos hK 5) (pow_pos hK 14)
  exact Nat.mul_pos (Nat.mul_pos g g) (Nat.mul_pos Fintype.card_pos Fintype.card_pos)

end CST2.HybridDKTFee
#print axioms CST2.HybridDKTFee.arithmetic
#print axioms CST2.HybridDKTFee.transfer
#print axioms CST2.HybridDKTFee.joint
