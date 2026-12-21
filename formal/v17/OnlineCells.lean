import OnlineLoss

/-! Prove equality of the simulated execution law and a finite uniform
tape by local partition counts. Child assignments may vary by history.
Empty cells need no conditions on their descendants. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.OnlineCells
open OnlineLoss
set_option maxHeartbeats 1400000

variable {Ω W A : Type} {p t : ℕ}

def child (s : Finset Ω) (answer : Ω → A) (a : A) : Finset Ω :=
  s.filter fun x => answer x = a

def splitLaw [Fintype A] (s : Finset Ω) (answer : Ω → A) (law : Law A) : Prop :=
  ∀ a, ((child s answer a).card : ℚ) = s.card * law.mass a

inductive Cells (out : Ω → W) (P : Ω → ℕ) : {p : ℕ} → Exec W t p → Finset Ω → Prop
  | vacant {p : ℕ} (d : Exec W t p) : Cells out P d ∅
  | stop {p : ℕ} {s : Finset Ω} {w : W}
      (ok : ∀ x ∈ s, out x = w ∧ P x = p) : Cells out P (.stop (t:=t) (p:=p) w) s
  | same {p : ℕ} {A : Type} [Fintype A] {k : Law A} {next : A → Exec W t p}
      {s : Finset Ω} (answer : Ω → A) (localLaw : splitLaw s answer k)
      (nextCells : ∀ a, Cells out P (next a) (child s answer a)) :
      Cells out P (.same k next) s
  | fresh {p : ℕ} {A : Type} [Fintype A] {hp : p < t} {k : Step A t p}
      {next : A → Exec W t (p+1)} {s : Finset Ω} (answer : Ω → A)
      (localLaw : splitLaw s answer k.model)
      (nextCells : ∀ a, Cells out P (next a) (child s answer a)) :
      Cells out P (.fresh hp k next) s

theorem disintegrate [Fintype A] {s : Finset Ω} {answer : Ω → A} {k : Law A}
    (law : splitLaw s answer k) (u : A → ℚ) (v : Ω → ℚ)
    (h : ∀ a, ((child s answer a).card : ℚ) * u a = ∑ x ∈ child s answer a, v x) :
    (s.card : ℚ) * weighted k u = ∑ x ∈ s, v x := by
  calc
    _ = ∑ a, ∑ x ∈ child s answer a, v x := by
      rw [weighted, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [← mul_assoc, ← law a, h a]
    _ = _ := by
      simp only [child, sum_filter]
      rw [sum_comm]
      simp

variable {out : Ω → W} {P : Ω → ℕ}

theorem aggregate {s : Finset Ω} {d : Exec W t p} (h : Cells out P d s)
    (f : W → ℕ → ℚ) :
    (s.card : ℚ) * expect d false f = ∑ x ∈ s, f (out x) (P x) := by
  induction h with
  | vacant => simp
  | @stop p s w ok =>
    rw [expect, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl (fun x hx => by rw [(ok x hx).1, (ok x hx).2])
  | same ans law _ ih => exact disintegrate law _ _ ih
  | fresh ans law _ ih => exact disintegrate law _ _ ih

theorem realize [Fintype Ω] [Nonempty Ω] {d : Exec W t 0} (h : Cells out P d univ) :
    Matches d out P := by
  intro f
  have hpos : (0 : ℚ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  apply (eq_div_iff hpos.ne').mpr
  rw [mul_comm, ← card_univ]
  exact aggregate h f

end CST2.OnlineCells
#print axioms CST2.OnlineCells.disintegrate
#print axioms CST2.OnlineCells.aggregate
#print axioms CST2.OnlineCells.realize
