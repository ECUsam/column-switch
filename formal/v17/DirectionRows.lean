import Eliminate
import Mathlib.Algebra.Module.Pi
import Mathlib.LinearAlgebra.Span.Basic

/-! The pivot identity as an equality of functions on a finite solution set.
Only the one pure power at the pivot survives reduction modulo lower weights. -/
open Finset
noncomputable section
namespace CST2.DirectionRows
open Eliminate

variable {E : Type} [Field E] {m k : ℕ}

def powAt (S : Finset (Fin k → E)) (i : Fin k) (e : ℕ) : (↥S → E) :=
  fun x => x.val i ^ e

theorem expand (u : (Fin m → E) →ₗ[E] E) (x : Fin m → E) :
    ∑ i, (u (Pi.single i 1)) * x i = u x := by
  have hx : ∑ i, x i • (Pi.single i (1:E) : Fin m → E) = x := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [← hx, map_sum]
  exact sum_congr rfl (fun i _ => by rw [map_smul, smul_eq_mul, mul_comm])

theorem row (S : Finset (Fin k → E)) (A : (Fin m → E) →ₗ[E] (Fin k → E))
    (B : (Fin k → E) →ₗ[E] (Fin k → E)) (b : Fin k → E)
    (hs : ∀ x : ↥S, A (H m x.val) + B x.val = b) (u : (Fin k → E) →ₗ[E] E) :
    (∑ l : Fin m, u (A (Pi.single l 1)) •
      (∑ i : Fin k, powAt S i (l.val+i.val+2))) +
    (∑ i : Fin k, u (B (Pi.single i 1)) • powAt S i 1) = (u b) • (1 : ↥S → E) := by
  funext x
  have evalSum {l : ℕ} (v : Fin l → ↥S → E) :
      (∑ i, v i) x = ∑ i, v i x := by
    exact map_sum (LinearMap.proj (R := E) (φ := fun _ : ↥S => E) x) v univ
  simp only [Pi.add_apply, evalSum, Pi.smul_apply, smul_eq_mul, Pi.one_apply,
    mul_one, powAt, pow_one]
  change (∑ l, u.comp A (Pi.single l 1) * H m x.val l) +
    (∑ i, u.comp B (Pi.single i 1) * x.val i) = u b
  rw [expand, expand, LinearMap.comp_apply, LinearMap.comp_apply, ← map_add, hs x]

theorem isolate {V : Type} [AddCommGroup V] [Module E V] (W : Submodule E V)
    (v : Fin m → V) (p : Fin m) (ht : ∑ l, v l ∈ W)
    (ho : ∀ l, l ≠ p → v l ∈ W) : v p ∈ W := by
  have he : ∑ l ∈ univ.erase p, v l ∈ W :=
    W.sum_mem (fun l hl => ho l (mem_erase.mp hl).1)
  rw [← add_sum_erase _ _ (mem_univ p)] at ht
  exact (W.add_mem_iff_left he).mp ht

theorem reduce (S : Finset (Fin k → E)) (A : (Fin m → E) →ₗ[E] (Fin k → E))
    (B : (Fin k → E) →ₗ[E] (Fin k → E)) (b : Fin k → E)
    (hs : ∀ x : ↥S, A (H m x.val) + B x.val = b)
    (p : Fin m) (u : (Fin k → E) →ₗ[E] E)
    (hn : u (A (Pi.single p 1)) ≠ 0)
    (hz : ∀ l, p < l → u (A (Pi.single l 1)) = 0)
    (j : Fin k) (w : Fin k → ℕ) (hw : ∀ i, 0 < w i)
    (hmax : ∀ i, i ≠ j → (p.val+i.val+2)*w i < (p.val+j.val+2)*w j)
    (W : Submodule E (↥S → E)) (ho : 1 ∈ W)
    (hpow : ∀ i e, e * w i < (p.val+j.val+2)*w j → powAt S i e ∈ W) :
    powAt S j (p.val+j.val+2) ∈ W := by
  have hle (i : Fin k) : (p.val+i.val+2)*w i ≤ (p.val+j.val+2)*w j := by
    by_cases hi : i = j
    · subst i; exact le_rfl
    · exact (hmax i hi).le
  have he := row S A B b hs u
  have ha : (∑ i : Fin k, u (B (Pi.single i 1)) • powAt S i 1) ∈ W :=
    W.sum_mem fun i _ => W.smul_mem _ (hpow i 1
      (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega) (hw i)) (hle i)))
  have hall := (W.add_mem_iff_left ha).mp (he.symm ▸ W.smul_mem (u b) ho)
  have hp : u (A (Pi.single p 1)) • (∑ i, powAt S i (p.val+i.val+2)) ∈ W := by
    apply isolate W (fun l => u (A (Pi.single l 1)) •
      (∑ i, powAt S i (l.val+i.val+2))) p hall
    intro l hl
    rcases lt_or_gt_of_ne hl with h|h
    · refine W.smul_mem _ (W.sum_mem fun i _ => hpow i _ ?_)
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega) (hw i)) (hle i)
    · rw [hz l h, zero_smul]
      exact W.zero_mem
  have hsum := W.smul_mem (u (A (Pi.single p 1)))⁻¹ hp
  rw [inv_smul_smul₀ hn] at hsum
  exact isolate W (fun i => powAt S i (p.val+i.val+2)) j hsum
    (fun i hi => hpow i _ (hmax i hi))

end CST2.DirectionRows
#print axioms CST2.DirectionRows.expand
#print axioms CST2.DirectionRows.row
#print axioms CST2.DirectionRows.isolate
#print axioms CST2.DirectionRows.reduce
