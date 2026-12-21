import V16Lists
import V17PathDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Local and global ingredients of the finite list experiment. A
slice is a mixture of admissible witnesses with one fixed hit count,
conditioned on a hit. Its cap is a transfer of linear inequalities. -/
open Finset Real
open scoped Classical
noncomputable section
namespace CST2.V17Core
open V16Lists
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000

variable {X B Y : Type} [Fintype X]

def divg (u v : X → ℝ) := ∑ x, u x * Real.log (u x / v x)

structure Slice (ok : Finset X → Prop) (H : X → Prop) (fee : Finset X → ℝ)
    (p f : ℝ) (u : X → ℝ) : Prop where
  pos : 0 < p
  nonneg : ∀ x, 0 ≤ u x
  total : ∑ x, u x = 1
  support : ∀ x, 0 < u x → H x
  cap : ∀ (P : X → Prop) (a b t : ℝ), 0 ≤ t →
    (∀ R, ok R → t * ((R.filter P).card:ℝ) / R.card ≤ a + b * fee R) →
    t * p * (∑ x, if P x then u x else 0) ≤ a + b * f

structure Prior (X : Type) [Fintype X] where
  val : X → ℝ
  pos : ∀ x, 0 < val x
  total : ∑ x, val x ≤ 1

structure Model (X B Y : Type) [Fintype X] [Fintype B] [Fintype Y] (e : Cost) (q : ℕ) where
  ok : Finset X → Prop
  hit : B → Y → X → Prop
  fee : B → Finset X → ℝ
  Z : B → Y → (X → ℝ) → ℝ
  size : Fintype.card X ≤ q^e.x
  card : ∀ R, ok R → R.card = e.m
  nonneg : ∀ b R, ok R → 0 ≤ fee b R
  zero : ∀ (v : Prior X) b y, 0 ≤ Z b y v.val
  row : ∀ (v : Prior X), ∑ b, ∑ y, Z b y v.val ≤ (e.c:ℝ) * Fintype.card B
  step : ∀ (v : Prior X) b y p f u, Slice ok (hit b y) (fee b) p f u →
    0 < Z b y v.val ∧
    ((e.s:ℝ) * (p - e.b/(e.m:ℝ)) - ((e.s:ℝ)+1) * f) * Real.log q ≤
      p * (((e.s:ℝ)+1) * divg u v.val + Real.log (Z b y v.val))

theorem indicator (P : X → Prop) (u : X → ℝ) :
    (∑ x, if P x then u x else 0) = ∑ x ∈ univ.filter P, u x :=
  (sum_filter ..).symm

end CST2.V17Core
