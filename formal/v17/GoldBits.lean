import GoldList
import GoldMarks

/-! Explicit 64-case local law. A pair marked on both sides forces
one inherited collision. A pair marked on exactly one side forces at
least one additional unit, either fresh or inherited. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.GoldBits
open GoldGap GoldMarks GoldTriple CodeProject
set_option maxHeartbeats 5000000
set_option maxRecDepth 6500

abbrev Mask := Bool × Bool
def l (x : Mask) : ℚ := if x.1 then 1 else 0
def r (x : Mask) : ℚ := if x.2 then 1 else 0
def double (x y : Mask) : ℚ := if x.1 && y.1 && x.2 && y.2 then 1 else 0
def single (x y : Mask) : Bool := (x.1 && y.1) != (x.2 && y.2)
def forced (x y z : Mask) :=
  D/3 * (double x y + double x z + double y z) +
    if single x y || single x z || single y z then 1 else 0

theorem patterns : ∀ a b c d e f : Bool,
    formula l r (l*r) (a,b) (c,d) (e,f) = forced (a,b) (c,d) (e,f) := by
  decide +kernel

variable {X I : Type} [DecidableEq I]
def mask (hit : X → Finset I) (i j : I) (x : X) : Mask :=
  (decide (i ∈ hit x),decide (j ∈ hit x))

theorem local_count (hit : X → Finset I) (i j : I) (x y z : X) :
    formula (mark hit i) (mark hit j) (mark hit i * mark hit j) x y z =
      forced (mask hit i j x) (mask hit i j y) (mask hit i j z) := by
  have h (x : X) : mark hit i x = l (mask hit i j x) := by simp [l,mask,mark]
  have h' (x : X) : mark hit j x = r (mask hit i j x) := by simp [r,mask,mark]
  simp only [formula,majority,pairs,mon,mixed,Pi.one_apply,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,h,h']
  exact patterns _ _ _ _ _ _

variable {F J : Type} [Field F] [Fintype F] [Fintype J] [Fintype I]

/-- The gate inputs here are inequalities on individual marked triples,
not an estimate of any average over a proposed list. -/
theorem scalar (A : I → J → F) (hn : Fintype.card I = 262144)
    (hz : ∀ u : J → F, u ≠ 0 → (univ.filter fun i => encode A u i = 0).card ≤ 37785)
    (side : I ≃ I) (p : I → (J → F) → (J → F) → (J → F) → ℚ)
    (upperAll : ∀ x y z, ∑ i, p i x y z ≤ n * price x y z)
    (localLaw : ∀ (s : Finset (J → F)) (hit : (J → F) → Finset I),
      (∀ x ∈ s, ∀ y ∈ s, ∀ i, i ∈ hit x → i ∈ hit y → encode A x i = encode A y i) →
      ∀ i, ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s,
        forced (mask hit i (side i) x) (mask hit i (side i) y) (mask hit i (side i) z) ≤ p i x y z) :
    scalarList A 99514 220000 := by
  refine GoldList.scalar A hn hz side p upperAll ?_
  intro s hit hc _ hag i
  apply GoldMarks.lower s hit hc i (side i) (p i)
  intro x hx y hy z hz'
  rw [local_count]
  exact localLaw s hit hag i x hx y hy z hz'

end CST2.GoldBits
#print axioms CST2.GoldBits.patterns
#print axioms CST2.GoldBits.local_count
#print axioms CST2.GoldBits.scalar
