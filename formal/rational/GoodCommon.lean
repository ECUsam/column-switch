import GoodMinimal

/-!
Simultaneous denominators over the base field using a maximal minimum degree.
There is no scalar extension, genericity assumption or loss at common zeros.
-/
noncomputable section
open Polynomial
namespace RationalSwitch.Good
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {n b l w : ℕ} {x V W : Fin n → F}
    {S : Finset (Fin n)} {D : F[X]}

/-- On a line through a direction of maximal minimum degree, some nonzero
slope has the same denominator up to a nonzero constant. -/
theorem common_on_line (hx : Function.Injective x) (hs : b + 2*l ≤ S.card)
    (hp : l + 1 < Fintype.card F) (hd : IsMinimal b l x S V D)
    (Q : F → F[X]) (hq : ∀ t : F, Admits b l x S (V + t • W) (Q t))
    (hdeg : ∀ t, (Q t).natDegree ≤ D.natDegree) : Represents b x S W D := by
  have hpair : ∀ t u, t ≠ u → D ∣ lcm (Q t) (Q u) := fun t u h =>
    pair_dvd hx hs hd h (hq t) (hq u)
  have e : ∃ t : F, t ≠ 0 ∧ D ∣ Q t := by
    by_contra! h
    have hle := slope_bound hd.1.1 Q (fun t => (hq t).1) hpair (Finset.univ.erase 0)
      (fun t ht => h t (Finset.mem_erase.mp ht).1)
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hle
    have := hd.1.2.1
    omega
  obtain ⟨t, ht, hdiv⟩ := e
  obtain ⟨a, ha, he⟩ := constant_multiple hdiv (hq t).1 (hdeg t)
  have hline : Represents b x S (V + t • W) D := by
    obtain ⟨P, hP, hfit⟩ := (hq t).2.2
    refine ⟨C a⁻¹ * P, (natDegree_C_mul_le _ _).trans_lt hP, ?_⟩
    intro i hi
    rw [eval_mul, eval_C, ← hfit i hi, he, eval_mul, eval_C]
    linear_combination -(D.eval (x i) * (V + t • W) i) * inv_mul_cancel₀ ha
  apply represents_combine hline hd.1.2.2 (a := t⁻¹) (c := -t⁻¹)
  intro i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -(W i) * inv_mul_cancel₀ ht

/-- A simultaneous exact denominator, with the original numerator bound.
The statement quantifies over every direction of the original word. -/
theorem common_denominator (hx : Function.Injective x) (hs : b + 2*l ≤ S.card)
    (hp : l + 1 < Fintype.card F) (word : Encoder F n w)
    (hall : ∀ a, ∃ D, Admits b l x S (word a) D) :
    ∃ D : F[X], D ≠ 0 ∧ D.natDegree ≤ l ∧ ∀ a, Represents b x S (word a) D := by
  choose Q hQ using fun a => choose_minimum (hall a)
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ
    (fun a => (Q a).natDegree) Finset.univ_nonempty
  refine ⟨Q a, (hQ a).1.1, (hQ a).1.2.1, fun v => ?_⟩
  apply common_on_line hx hs hp (hQ a) (fun t => Q (a + t • v))
  · intro t
    rw [← map_smul, ← map_add]
    exact (hQ _).1
  exact fun t => ha _ (Finset.mem_univ _)

end RationalSwitch.Good
