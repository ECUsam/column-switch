import TailBinding
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.Charpoly.Basic

/-!
# Eliminating the denominator-clearing witness

Cayley–Hamilton applies to multiplication by X^μ in the quotient by D,
including the zero-dimensional case D = 1.
-/

noncomputable section
open Polynomial
namespace ColumnSwitch.Tail
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] {μ : ℕ}

theorem clearing_exists (D : F[X]) (hd : D.Monic) (μ : ℕ) :
    ∃ Δ K : F[X], Δ.Monic ∧ Δ.natDegree = D.natDegree ∧ K * D = expand F μ Δ := by
  let _ : Module.Finite F (AdjoinRoot D) := hd.finite_adjoinRoot
  let x := AdjoinRoot.root D
  let T := Algebra.lmul F (AdjoinRoot D) (x ^ μ)
  have c : D ∣ expand F μ T.charpoly := by
    rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq, expand_aeval]
    exact Algebra.aeval_self_charpoly_lmul (R := F) (x ^ μ)
  obtain ⟨K, eq⟩ := c
  refine ⟨T.charpoly, K, T.charpoly_monic, ?_, (mul_comm _ _).trans eq.symm⟩
  rw [LinearMap.charpoly_natDegree]
  exact finrank_quotient_span_eq_natDegree

/-- A wrong folded coefficient permits at most H + r - 1 challenges.
The only rational witness in the hypotheses is the common representation
from the first response. No distinctness assumption across responses. -/
theorem direct_binding (hp : 0 < μ) (H r : ℕ)
    (D h : F[X]) (P : I → F[X]) (y : I → F) (θ : Fin μ → F)
    (hd : D.Monic) (dr : D.natDegree ≤ r)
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
  obtain ⟨Δ, K, hΔ, de, hK⟩ := clearing_exists D hd μ
  exact conditional_binding hp H r D Δ K h P y θ hd hΔ de hK dr dp dh hn bad S ok

end ColumnSwitch.Tail
