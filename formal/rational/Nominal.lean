import Lift

/-! Corollary 4.3 with the public table length n even when columns are absent.
The scalar certificate for the visible positions follows from list_restrict. -/

open Module Finset
open scoped Classical
noncomputable section
namespace CST2.Lift

variable {F I M V K U C : Type} [Field F] [Field K] [Module F K]
  [AddCommGroup M] [Module F M] [AddCommGroup V] [Module F V]
  [AddCommGroup U] [Module K U]
  [Fintype I] [Fintype C] [Fintype F] [Fintype K] [Fintype V]
  [FiniteDimensional F M] [FiniteDimensional F V] [FiniteDimensional K U]
  {φ : Chart F K V U} {T L : ℕ} {D : I → M}

/-- Uniform projection and batching, after fixing a good anchor and the claims.
The left-hand side is the bad count times c*q^4*Q². The sample space has
P*A elements. No division is used. -/
theorem nominal_projection {n : ℕ} (hL : ListBound F D T L) (hq : L < Fintype.card F)
    (hsize : Fintype.card I ≤ n) (hn : n - T < Fintype.card F)
    (hk : Fintype.card K = Fintype.card F ^ 3)
    (Y : I → V) (m : ℕ) (q₀ : Query φ M) (q : C → Query φ M) (star : C)
    (hg : Good φ D Y T m (q star)) :
    let qf := Fintype.card F
    let c := qf - (n - T)
    let J := (qf * L) / c
    let Q := Fintype.card K
    let P := (maps K U K).card
    let A := Fintype.card (C → K)
    c*qf^4*Q*(Q*(failures D Y T q₀ q).card) ≤
       ((2*J+m)*c*qf^4*Q + L*qf*Q^2 + 2*L*qf^6) * (P*A) := by
  intro qf c J Q P A
  let c' := qf - (Fintype.card I - T)
  have hn' : Fintype.card I - T < qf := by omega
  have hsmall : c ≤ c' := by omega
  have hp : (parentsAt F D Y T).card ≤ J := by
    have h := parents_card_le hL hq hn' Y
    apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hn)).mpr
    exact (Nat.mul_le_mul_left _ hsmall).trans
      ((Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hn')).mp h)
  have hc := event_cost hL hq Y m q₀ q star hg
  apply projection_budget_J hc hp (le_refl _)
  · have h := extension hL hq hn' (a := 3) (by decide) hk Y 2
    have hobs : (maps F V K).card ≤ P :=
      card_le_card_of_injOn φ.res.symm (fun _ _ => mem_maps _) φ.res.symm.injective.injOn
    change c' * (qf^4 * (bad (F := F) K D Y T 2).card) ≤
      qf * ((maps F V K).card * L) at h
    calc
      _ = c * (qf^4 * (bad (F := F) K D Y T 2).card) * A := by ring
      _ ≤ qf * (P * L) * A := Nat.mul_le_mul_right _
        ((Nat.mul_le_mul_right _ hsmall).trans
          (h.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hobs))))
      _ = _ := by ring
  · exact (Nat.mul_le_mul_right _ hsmall).trans (records hL hq hn' Y K 1)

end CST2.Lift

#print axioms CST2.Lift.nominal_projection
