import MotherProjection
import MotherBudget
import Joint

/-!
Compose Lemma 4.2 and Corollary 4.3 with their actual dependency order.
Declarations may be arbitrary functions of the seed, but do not see
the independent projection or batching coefficients.
-/
open Finset
open scoped Classical
noncomputable section
namespace CST2.MotherJoint
open MotherAnchor MotherTable Tensor Coordinates CST2.Bind
set_option maxHeartbeats 1200000

variable {F K N C : Type} [Field F] [Field K] [Algebra F K]
  [Fintype F] [Fintype K] [Fintype N] [Fintype C] {a b n m T L : ℕ}
  {D : N → Word Bool b → F}

/-- The unconditional finite experiment. The bound is ε_anc + ε_proj,
with each denominator cleared separately as u and v. -/
theorem adaptive_anchor (hL : ListBound F D T L) (hq : L < Fintype.card F)
    (hN : Fintype.card N ≤ n) (hn : n - T < Fintype.card F) (hn2 : 2 ≤ n)
    (hk : Fintype.card K = Fintype.card F ^ 3) (Y : N → Word Bool a → F)
    (q₀ : Pair K a b → Claim F K a b)
    (claims : Pair K a b → C → Claim F K a b)
    (i j : Pair K a b → C)
    (val val' : Pair K a b → Word Bool a → K)
    (hi : ∀ z, claims z (i z) = query F (chi b z.1.2) (val z))
    (hj : ∀ z, claims z (j z) = query F (chi b z.2.2) (val' z)) :
    let q := Fintype.card F
    let Q := Fintype.card K
    let c := q - (n-T)
    let J := q*L/c
    let u := c^3 * (Q^2*m*(m-1)*(m-n))
    let t := (a+b)^2*J.choose 2*m*(m-1)*(m-n)*c^3 + b^2*(q^2*L)^3
    let v := c*q^4*Q*Q
    let r := (2*J+m)*c*q^4*Q + L*q*Q^2 + 2*L*q^6
    let bad := jointBad (Valid K D Y T m)
      (fun z => sampleFailures D Y T (q₀ z) (claims z))
    u * v * bad.card ≤ (t*v + r*u)*Fintype.card ((Pair K a b) × Head.Draw K C a) := by
  intro q Q c J u t v r bad
  refine joint_bound (Valid K D Y T m) (fun z => sampleFailures D Y T (q₀ z) (claims z))
    (u := u) (v := v) (t := t) (r := r) ?_ ?_
  · unfold u
    rw [Nat.mul_assoc (c^3)]
    exact two_anchors K hL hq hN hn hn2 Y
  · intro z hz
    unfold v
    rw [Nat.mul_assoc (c*q^4*Q)]
    exact MotherProjection.projection hL hq hN hn hk hz (q₀ z) (claims z)
      (i z) (j z) (hi z) (hj z)

def Fits (q Q n T L a b m : ℕ) : Prop :=
    let c := q - (n-T)
    let J := q*L/c
    let u := c^3 * (Q^2*m*(m-1)*(m-n))
    let t := (a+b)^2*J.choose 2*m*(m-1)*(m-n)*c^3 + b^2*(q^2*L)^3
    let v := c*q^4*Q*Q
    let r := (2*J+m)*c*q^4*Q + L*q*Q^2 + 2*L*q^6
    0 < u*v ∧ t < u ∧ 10^6*2^128*(t*v+r*u) < 170*(u*v)

/-- The joint charge itself is below 0.000170 at *each* of the six
specified parameter tuples. Use the exact integer floor for J. -/
theorem six (p : ℕ) (s : MotherBudget.Head)
    (field : p = 2013265921 ∨ p = 2130706433)
    (head : s = MotherBudget.dkt8 ∨ s = MotherBudget.dkt4 ∨ s = MotherBudget.hybrid) :
    Fits (p^2) ((p^2)^3) s.n s.T s.L s.a s.b (2^40) := by
  rcases field with rfl | rfl <;> rcases head with rfl | rfl | rfl <;>
    simp only [Fits, Nat.choose_two_right] <;> decide +kernel

theorem ratio {den num bad total : ℕ} (ht : 0 < total)
    (hn : 10^6*2^128*num < 170*den) (h : den*bad ≤ num*total) :
    10^6*2^128*bad < 170*total := by
  refine lt_of_not_ge (fun hx => ?_)
  apply (not_lt_of_ge (Nat.mul_le_mul_left den hx))
  calc
    _ = 10^6*2^128*(den*bad) := by ac_rfl
    _ ≤ 10^6*2^128*(num*total) := Nat.mul_le_mul_left _ h
    _ = 10^6*2^128*num*total := by ac_rfl
    _ < 170*den*total := Nat.mul_lt_mul_of_pos_right hn ht
    _ = _ := by ac_rfl

/-- The assumed list bound is supplied externally. Both anchors are
fixed before choosing the declarations. The projection is sampled last. -/
theorem certified (hL : ListBound F D T L) (hq : L < Fintype.card F)
    (hN : Fintype.card N ≤ n) (hn : n - T < Fintype.card F) (hn2 : 2 ≤ n)
    (hk : Fintype.card K = Fintype.card F ^ 3) (Y : N → Word Bool a → F)
    (cert : Fits (Fintype.card F) (Fintype.card K) n T L a b m)
    (q₀ : Pair K a b → Claim F K a b)
    (claims : Pair K a b → C → Claim F K a b)
    (i j : Pair K a b → C)
    (val val' : Pair K a b → Word Bool a → K)
    (hi : ∀ z, claims z (i z) = query F (chi b z.1.2) (val z))
    (hj : ∀ z, claims z (j z) = query F (chi b z.2.2) (val' z)) :
    (∃ z, Valid K D Y T m z) ∧
    10^6*2^128 * (jointBad (Valid K D Y T m)
      (fun z => sampleFailures D Y T (q₀ z) (claims z))).card <
        170*Fintype.card ((Pair K a b) × Head.Draw K C a) := by
  refine ⟨exists_pair K hL hq hN hn hn2 Y cert.2.1,
    ratio ?_ cert.2.2
      (adaptive_anchor hL hq hN hn hn2 hk Y q₀ claims i j val val' hi hj)⟩
  simp only [Pair, Draw, Fintype.card_prod, word_card]
  have h : 0 < Fintype.card K := Fintype.card_pos
  have g := Nat.mul_pos (pow_pos h a) (pow_pos h b)
  exact Nat.mul_pos (Nat.mul_pos g g) (Nat.mul_pos Fintype.card_pos Fintype.card_pos)

end CST2.MotherJoint
#print axioms CST2.MotherJoint.adaptive_anchor
#print axioms CST2.MotherJoint.six
#print axioms CST2.MotherJoint.ratio
#print axioms CST2.MotherJoint.certified
