import Corollary43
import Joint

/-!
Compose Lemma 4.2 and Corollary 4.3 with their actual dependency order.
Declarations may be arbitrary functions of the seed, but do not see
the independent projection or batching coefficients.
-/
open Finset
open scoped Classical
noncomputable section
namespace CST2.Head
open Tensor Coordinates CST2.Bind
set_option maxHeartbeats 1200000

variable {F K N C : Type} [Field F] [Field K] [Algebra F K]
  [Fintype F] [Fintype K] [Fintype N] [Fintype C] {a b n m T L : ℕ}
  {D : N → Word Bool b → F} {Y : N → Word Bool a → F}

/-- The unconditional finite experiment. The bound is ε_anc + ε_proj,
with each denominator cleared separately as u and v. -/
theorem adaptive_anchor (hL : ListBound F D T L) (hq : L < Fintype.card F)
    (hN : Fintype.card N ≤ n) (hn : n - T < Fintype.card F) (hm : n < m)
    (hk : Fintype.card K = Fintype.card F ^ 3) (Y : N → Word Bool a → F)
    (q₀ : Word K a × Word K b → Claim F K a b)
    (claims : Word K a × Word K b → C → Claim F K a b)
    (star : Word K a × Word K b → C)
    (val : Word K a × Word K b → Word Bool a → K)
    (ha : ∀ z, claims z (star z) = query F (chi b z.2) (val z)) :
    let q := Fintype.card F
    let Q := Fintype.card K
    let c := q - (n-T)
    let J := q*L/c
    let u := c^3 * (Q*m*(m-1)*(m-n))
    let t := (a+b)*J.choose 2*m*(m-1)*(m-n)*c^3 + b*(q^2*L)^3
    let v := c*q^4*Q*Q
    let r := (2*J+m)*c*q^4*Q + L*q*Q^2 + 2*L*q^6
    let bad := jointBad (Valid K D Y T m)
      (fun z => sampleFailures D Y T (q₀ z) (claims z))
    u * v * bad.card ≤ (t*v + r*u)*Fintype.card ((Word K a × Word K b) × Draw K C a) := by
  intro q Q c J u t v r bad
  refine joint_bound (Valid K D Y T m) (fun z => sampleFailures D Y T (q₀ z) (claims z))
    (u := u) (v := v) (t := t) (r := r) ?_ ?_
  · unfold u
    rw [Nat.mul_assoc (c^3)]
    exact lemma42 K hL hq hN hn hm Y
  · intro z hz
    unfold v
    rw [Nat.mul_assoc (c*q^4*Q)]
    exact corollary43 hL hq hN hn hk hz (q₀ z) (claims z) (star z) (ha z)

end CST2.Head
#print axioms CST2.Head.adaptive_anchor
