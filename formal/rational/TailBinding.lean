import TailSections

/-!
# Conditional binding from jointly passing columns

The good-multiplier event supplies a common denominator on the agreement set.
The construction also supplies a monic Δ of degree deg D with D ∣ Δ(X^μ).
Given those witnesses, this file proves the distinct-challenge bound against
arbitrary second responses and arbitrary choices of jointly passing columns.
-/

noncomputable section
open Polynomial
namespace ColumnSwitch.Tail
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] {μ : ℕ}

theorem numerator_budget (P D Δ K : F[X]) (hp : 0 < μ) (H r : ℕ)
    (hd : D.Monic) (hΔ : Δ.Monic) (de : Δ.natDegree = D.natDegree)
    (hK : K * D = expand F μ Δ) (dr : D.natDegree ≤ r)
    (dp : P.natDegree < H * μ + r) (u : Fin μ) :
    (block u (K * P)).natDegree ≤ H + r - 1 := by
  have kn : K ≠ 0 := by
    intro hz
    apply (expand_ne_zero hp).mpr hΔ.ne_zero
    rw [← hK, hz, zero_mul]
  have eq : K.natDegree + D.natDegree = D.natDegree * μ := by
    rw [← natDegree_mul kn hd.ne_zero, hK, natDegree_expand, de]
  have le : K.natDegree + r ≤ r * μ := by
    calc
      _ = K.natDegree + D.natDegree + (r - D.natDegree) := by omega
      _ ≤ D.natDegree * μ + (r - D.natDegree) * μ := by
          rw [eq]
          exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hp) _
      _ = r * μ := by rw [← add_mul, Nat.add_sub_of_le dr]
  have bound : (K * P).natDegree < (H + r) * μ := by
    apply lt_of_le_of_lt natDegree_mul_le
    rw [add_mul]
    omega
  rw [natDegree_le_iff_coeff_eq_zero]
  intro v hv
  rw [block_coeff]
  exact coeff_eq_zero_of_natDegree_lt
    (bound.trans_le ((Nat.mul_le_mul_right μ (show H + r ≤ v by omega)).trans
      (Nat.le_add_right _ _)))

/-- From the second response on jointly passing columns to the component
equations. The joint set can depend on ζ. -/
theorem split_columns (α : J → F) (hα : Function.Injective α)
    (U : I → J → F) (P L : I → F[X]) (D g Δ K : F[X]) (b : ℕ)
    (hK : K * D = expand F μ Δ)
    (hP : ∀ i j, (P i).eval (α j) = D.eval (α j) * U i j)
    (hg : ∀ j, g.eval (α j) = ∑ i, (L i).eval (α j ^ μ) * U i j)
    (dg : D.natDegree + g.natDegree ≤ b)
    (dP : ∀ i, (L i).natDegree * μ + (P i).natDegree ≤ b)
    (hn : b < Fintype.card J) (u : Fin μ) :
    Δ * block u g = ∑ i, L i * block u (K * P i) := by
  have e : D * g = ∑ i, expand F μ (L i) * P i := by
    apply joint_columns α hα U P (fun i ↦ expand F μ (L i)) D g b hP _ dg _ hn
    · simpa only [expand_eval] using hg
    · simpa only [natDegree_expand] using dP
  rw [← block_factor, ← hK, mul_assoc, e, Finset.mul_sum, block_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [mul_left_comm, block_factor]

/-- The direct long-division readout, weighted as in the first nine folds. -/
def direct (D : F[X]) (P : I → F[X]) (y : I → F) (θ : Fin μ → F) (v : ℕ) : F :=
  ∑ u, ∑ i, (θ u * y i) * ((P i) /ₘ D).coeff (v * μ + u.val)

/-- For each ζ the prover may choose its own second response, lift and joint
support. The fixed data D, P, h, y and θ are outside that quantifier. -/
theorem conditional_binding (hp : 0 < μ) (H r : ℕ)
    (D Δ K h : F[X]) (P : I → F[X]) (y : I → F) (θ : Fin μ → F)
    (hd : D.Monic) (hΔ : Δ.Monic) (de : Δ.natDegree = D.natDegree)
    (hK : K * D = expand F μ Δ) (dr : D.natDegree ≤ r)
    (dp : ∀ i, (P i).natDegree < H * μ + r) (dh : h.natDegree < H)
    (hn : H * μ + r + 5 * μ ≤ Fintype.card J)
    (bad : ∃ v < H, h.coeff v ≠ direct D P y θ v)
    (S : Finset F)
    (ok : ∀ ζ ∈ S, ∃ (L : I → F[X]) (g : F[X]) (α : J → F) (U : I → J → F),
      Function.Injective α ∧
      (∀ i, (L i).natDegree ≤ 5) ∧ g.natDegree < H * μ + 5 * μ ∧
      (∀ i j, (P i).eval (α j) = D.eval (α j) * U i j) ∧
      (∀ j, g.eval (α j) = ∑ i, (L i).eval (α j ^ μ) * U i j) ∧
      (∀ i, (L i).eval ζ = y i) ∧
      h.eval ζ = ∑ u, θ u * (block u g).eval ζ) :
    S.card ≤ H + r - 1 := by
  let A := fun (i : I) (u : Fin μ) ↦ block u (K * P i)
  refine binding Δ h hΔ A y θ (H + r - 1) H (by omega) ?_ ?_ S ?_
  · exact fun i u ↦ numerator_budget (P i) D Δ K hp H r hd hΔ de hK dr (dp i) u
  · obtain ⟨v, hv, hw⟩ := bad
    refine ⟨v, hv, ?_⟩
    simpa only [read, A, quotient_block _ _ _ _ _ hd hΔ hK, block_coeff, direct] using hw
  · intro ζ hζ
    obtain ⟨L, g, α, U, hα, dL, dg, hP, hg, lift, link⟩ := ok ζ hζ
    refine ⟨L, fun u ↦ block u g, ?_, lift, link⟩
    apply split_columns α hα U P L D g Δ K (H * μ + r + 5 * μ - 1) hK hP hg
    · omega
    · intro i
      have l := Nat.mul_le_mul_right μ (dL i)
      have d := dp i
      omega
    · omega

/-- Joint column counts and residual degree bounds for P1, v4 and v4 large tail. -/
theorem profiles :
    (32 * 32 + 226 + 5 * 32 ≤ 1523 ∧ 32 + 226 - 1 = 257) ∧
    (32 * 32 + 271 + 5 * 32 ≤ 1837 ∧ 32 + 271 - 1 = 302) ∧
    (32 * 32 + 359 + 5 * 32 ≤ 2101 ∧ 32 + 359 - 1 = 390) := by
  decide

end ColumnSwitch.Tail
