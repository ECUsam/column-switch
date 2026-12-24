import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith

/-! The accepted alphabet in the degree-six linkage test. Counting the
nonzero fixed points reduces to the kernel of a power map on the cyclic
unit group. The same computation covers both frozen primes. -/
open Finset
open scoped Classical
noncomputable section
namespace RationalSwitch.Prefix

abbrev DegreeSix (p : ℕ) (K : Type) [Field K] :=
  {x : K // x^(p^2) ≠ x ∧ x^(p^3) ≠ x}

variable {K : Type} [Field K]

theorem unit_fixed (u : Kˣ) (d : ℕ) :
    u ∈ (powMonoidHom d : Kˣ →* Kˣ).ker ↔ (u : K)^(d+1) = (u : K) := by
  rw [MonoidHom.mem_ker, powMonoidHom_apply, pow_succ]
  constructor
  · intro h
    rw [← Units.val_pow_eq_pow_val, h, Units.val_one, one_mul]
  · intro h
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact mul_right_cancel₀ u.ne_zero (h.trans (one_mul _).symm)

abbrev Kernel (K : Type) [Field K] (d : ℕ) :=
  ↥(powMonoidHom d : Kˣ →* Kˣ).ker

def addZero (d : ℕ) : Option (Kernel K d) → {x : K // x^(d+1) = x}
  | none => ⟨0,zero_pow (Nat.succ_ne_zero _)⟩
  | some u => ⟨u.val.val, (unit_fixed u.val d).mp u.property⟩

theorem addZero_bijective (d : ℕ) : Function.Bijective (addZero (K := K) d) := by
  constructor
  · intro x y eq
    have h := congrArg Subtype.val eq
    cases x <;> cases y
    · rfl
    · rename_i y
      exact (y.val.ne_zero h.symm).elim
    · rename_i x
      exact (x.val.ne_zero h).elim
    · exact congrArg some (Subtype.ext (Units.ext h))
  · rintro ⟨x,hx⟩
    by_cases h : x = 0
    · exact ⟨none, Subtype.ext h.symm⟩
    · exact ⟨some ⟨Units.mk0 x h, (unit_fixed (Units.mk0 x h) d).mpr hx⟩, rfl⟩

theorem fixed_count [Fintype K] {p : ℕ} (hp : 0 < p)
    (size : Fintype.card K = p^6) {d : ℕ} (dvd : d ∣ 6) :
    (univ.filter (fun x : K => x^(p^d) = x)).card = p^d := by
  have pos := pow_pos hp d
  let m := p^d - 1
  have em : m+1 = p^d := Nat.sub_add_cancel pos
  have hk : Fintype.card (Kernel K m) = m := by
    rw [← Nat.card_eq_fintype_card, IsCyclic.card_powMonoidHom_ker, Nat.card_units,
      Nat.card_eq_fintype_card,size]
    exact Nat.gcd_eq_right (Nat.pow_sub_one_dvd_pow_sub_one p dvd)
  calc
    _ = Fintype.card {x : K // x^(p^d) = x} := (Fintype.card_subtype _).symm
    _ = Fintype.card {x : K // x^(m+1) = x} := by rw [em]
    _ = Fintype.card (Option (Kernel K m)) :=
      (Fintype.card_congr (Equiv.ofBijective _ (addZero_bijective m))).symm
    _ = _ := by rw [Fintype.card_option,hk,em]

theorem degree_count (p : ℕ) (K : Type) [Field K] [Fintype K] [Fact p.Prime]
    (h : Fintype.card K = p^6) :
    Fintype.card (DegreeSix p K) + p^2 + p^3 = p^6 + p := by
  have hp := (Fact.out : p.Prime).pos
  let u := fun x : K => x^(p^2) = x
  let v := fun x : K => x^(p^3) = x
  have hu := fixed_count hp h (by decide : 2 ∣ 6)
  have hv := fixed_count hp h (by decide : 3 ∣ 6)
  have hz := fixed_count hp h (by decide : 1 ∣ 6)
  rw [pow_one] at hz
  have pair : univ.filter u ∩ univ.filter v = univ.filter (fun x : K => x^p = x) := by
    ext x
    simp only [mem_inter, mem_filter, mem_univ, true_and, u, v]
    have step : x^(p^3) = (x^(p^2))^p := by rw [← pow_mul, ← pow_succ]
    constructor
    · rintro ⟨a,b⟩
      rw [step,a] at b
      exact b
    · intro a
      have b : x^(p^2) = x := by rw [pow_two, pow_mul, a, a]
      exact ⟨b,by rw [step,b,a]⟩
  have sum := card_union_add_card_inter (univ.filter u) (univ.filter v)
  rw [pair,hz,← filter_or] at sum
  have c := card_filter_add_card_filter_not (s := (univ : Finset K)) (fun x => u x ∨ v x)
  rw [card_univ,h] at c
  have hsize : Fintype.card (DegreeSix p K) =
      (univ.filter fun x => ¬ (u x ∨ v x)).card := by
    rw [Fintype.card_subtype]
    simp only [not_or,u,v,ne_eq]
  rw [hsize]
  change (univ.filter u).card = _ at hu
  change (univ.filter v).card = _ at hv
  omega

theorem degree_card (p : ℕ) (K : Type) [Field K] [Fintype K] [Fact p.Prime]
    (h : Fintype.card K = p^6) :
    (Fintype.card (DegreeSix p K) : ℚ) = (p:ℚ)^6 - (p:ℚ)^3 - (p:ℚ)^2 + p := by
  have e := congrArg (Nat.cast : ℕ → ℚ) (degree_count p K h)
  simp only [Nat.cast_add, Nat.cast_pow] at e
  linarith only [e]

end RationalSwitch.Prefix
