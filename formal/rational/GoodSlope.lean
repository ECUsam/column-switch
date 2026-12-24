import GoodDual

/-!
A finite-field alternative to the infinite-field covering argument.
If D divides every pairwise lcm, at most deg D members miss a factor of D.
The proof uses a descending gcd and is independent of the field size.
-/
noncomputable section
open Polynomial
namespace RationalSwitch.Good
open scoped Classical
variable {F : Type} [Field F]

theorem constant_of_degree_zero {D : F[X]} (hD : D ≠ 0) (hd : D.natDegree = 0) :
    ∃ a : F, a ≠ 0 ∧ D = C a := by
  obtain ⟨a, ha⟩ := natDegree_eq_zero.mp hd
  refine ⟨a, ?_, ha.symm⟩
  rintro rfl
  exact hD (ha.symm.trans (map_zero _))

theorem constant_multiple {D H : F[X]} (h : D ∣ H) (hne : H ≠ 0)
    (hdeg : H.natDegree ≤ D.natDegree) : ∃ a : F, a ≠ 0 ∧ H = D * C a := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨hD, hk⟩ := mul_ne_zero_iff.mp hne
  rw [natDegree_mul hD hk] at hdeg
  obtain ⟨a, ha, e⟩ := constant_of_degree_zero hk (by omega)
  exact ⟨a, ha, by rw [e]⟩

private theorem strict_drop {H K : F[X]} (hne : H ≠ 0) (h : ¬ H ∣ K) :
    (gcd H K).natDegree < H.natDegree := by
  by_contra! hdeg
  obtain ⟨a, ha, e⟩ := constant_multiple (gcd_dvd_left H K) hne hdeg
  apply h
  apply dvd_trans _ (gcd_dvd_right H K)
  exact ⟨C a⁻¹, by rw [show H * C a⁻¹ = gcd H K * C a * C a⁻¹ from
    congrArg (· * C a⁻¹) e, mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, mul_one]⟩

private theorem lcm_gcd {A B D Q : F[X]} (hQ : Q ≠ 0)
    (ha : D ∣ lcm A Q) (hb : D ∣ lcm B Q) : D ∣ lcm (gcd A B) Q := by
  let G := gcd (gcd A B) Q
  have helper : ∀ P : F[X], gcd A B ∣ P → D ∣ lcm P Q → G * D ∣ P * Q := by
    intro P hP hd
    apply (gcd_mul_lcm P Q).dvd_iff_dvd_right.mp
    exact mul_dvd_mul (dvd_gcd ((gcd_dvd_left _ _).trans hP) (gcd_dvd_right _ _)) hd
  apply (mul_dvd_mul_iff_left (show G ≠ 0 from gcd_ne_zero_of_right hQ)).mp
  apply (gcd_mul_lcm (gcd A B) Q).dvd_iff_dvd_right.mpr
  apply (gcd_mul_right' Q A B).dvd_iff_dvd_right.mp
  exact dvd_gcd (helper A (gcd_dvd_left A B) ha) (helper B (gcd_dvd_right A B) hb)

/-- Each exceptional slope strictly decreases the running gcd.
The invariant for future slopes is divisibility of the pairwise lcm. -/
theorem slope_bound {D : F[X]} (hD : D ≠ 0) (Q : F → F[X]) (hne : ∀ t, Q t ≠ 0)
    (hpair : ∀ t u, t ≠ u → D ∣ lcm (Q t) (Q u))
    (T : Finset F) (hT : ∀ t ∈ T, ¬ D ∣ Q t) : T.card ≤ D.natDegree := by
  suffices ∃ H : F[X], H ≠ 0 ∧ H.natDegree + T.card ≤ D.natDegree ∧
      ∀ u ∉ T, D ∣ lcm H (Q u) by
    obtain ⟨_, _, h, _⟩ := this
    omega
  induction T using Finset.induction_on with
  | empty => exact ⟨D, hD, by simp, fun u _ => dvd_lcm_left _ _⟩
  | @insert t T ht ih =>
    obtain ⟨H, hH, hdeg, hrest⟩ := ih (fun u hu => hT u (Finset.mem_insert_of_mem hu))
    have hnot : ¬ H ∣ Q t := fun h => hT t (Finset.mem_insert_self _ _)
      ((hrest t ht).trans (lcm_dvd h (dvd_refl _)))
    refine ⟨gcd H (Q t), gcd_ne_zero_of_left hH, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem ht]
      have := strict_drop hH hnot
      omega
    intro u hu
    have e : t ≠ u := fun e => hu (e ▸ Finset.mem_insert_self _ _)
    have h : u ∉ T := fun h => hu (Finset.mem_insert_of_mem h)
    exact lcm_gcd (hne u) (hrest u h) (hpair t u e)

end RationalSwitch.Good
