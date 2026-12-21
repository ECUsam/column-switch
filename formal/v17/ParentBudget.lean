import Projection

/-!
Parent counting and the general budget in Section 4.1.
I contains present columns. No completion is counted as a hit.
The budget theorem below takes a cost inequality as input. It does not
assert the incidence lemma or the cover of the protocol failure event.
-/
open Module Finset
open scoped Classical
noncomputable section
namespace CST2

section Count

variable {F I M V : Type} [Field F] [Fintype F] [Fintype I]
  [AddCommGroup M] [Module F M] [FiniteDimensional F M]
  [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  {D : I → M} {T L : ℕ}

/-- Restrict a scalar certificate to the available columns, using arbitrary
filler outside the image. Only the implication from observed hits is needed. -/
theorem list_restrict {I' : Type} [Fintype I'] (hL : ListBound F D T L) (e : I' ↪ I) :
    ListBound F (D ∘ e) T L := by
  intro y
  let z := Function.extend e y (fun _ => (0 : F))
  refine (card_le_card ?_).trans (hL z)
  intro x hx
  obtain ⟨hm, ht⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hm, ht.trans ?_⟩
  apply card_le_card_of_injOn e
  · intro i hi
    apply mem_supp.mpr
    have he : z (e i) = y i := e.injective.extend_apply y _ i
    rw [he]
    exact mem_supp.mp hi
  · exact e.injective.injOn

/-- Actual parent maps rather than supports. -/
def parentsAt (F : Type) [Field F] [Module F M] [Module F V] [FiniteDimensional F M]
    [Fintype V] (D : I → M) (Y : I → V) (T : ℕ) : Finset (M →ₗ[F] V) :=
  (maps F M V).filter fun X => T ≤ (supp D Y X).card

/-- Count actual parents by injecting them into the zero-rank records for
the observation alphabet V. The identity observation preserves every hit. -/
theorem parents_card_le [Fintype V] (hL : ListBound F D T L) (hq : L < Fintype.card F)
    (hn : Fintype.card I - T < Fintype.card F) (Y : I → V) :
    (parentsAt F D Y T).card ≤
      (Fintype.card F * L) / (Fintype.card F - (Fintype.card I - T)) := by
  have hcap := records hL hq hn Y V 0
  rw [show 0 + 1 = (1 : ℕ) from rfl, pow_one] at hcap
  apply Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hn) |>.mpr
  rw [Nat.mul_comm]
  refine le_trans (Nat.mul_le_mul_left _ ?_) hcap
  apply card_le_card_of_injOn (supp D Y)
  · intro X hx
    have ht := (mem_filter.mp hx).2
    let p : V →ₗ[F] V := LinearMap.id
    have hker : resid F D Y (supp D Y X) ≤ LinearMap.ker p :=
      covers_kills (p := p) (x := X) (by exact Subset.rfl)
    have hz : resid F D Y (supp D Y X) = ⊥ := by
      apply le_bot_iff.mp
      simpa [p] using hker
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ht, p, X, rfl⟩, ?_⟩
    rw [hz, finrank_bot]
  · intro X hx X' _ he
    obtain ⟨R, hr⟩ := LinearMap.exists_rightInverse_of_surjective _
      (list_rank (s := supp D Y X) hL hq (mem_filter.mp hx).2)
    exact (interp_unique (p := LinearMap.id) (x := X) (Y := Y) hr (by exact Subset.rfl)).trans
      (interp_unique (p := LinearMap.id) (x := X') (Y := Y) hr he.le).symm

end Count

/-- Keep the scalar cap L in the rank-one and higher-rank terms.
Only the zero-rank term depends on the upper bound J for the parents. -/
theorem projection_budget_J {q c Q L J m P H p M r fail : ℕ}
    (cost : Q*fail ≤ (2*p+r)*Q*P + Q^2*H + 2*M*P)
    (parents : p ≤ J) (directions : r ≤ m)
    (high : c*q^4*H ≤ q*L*P) (off : c*M ≤ q^2*L) :
    c*q^4*Q*fail ≤ ((2*J+m)*c*q^4*Q + L*q*Q^2 + 2*L*q^6) * P := by
  calc
    _ = c*q^4*(Q*fail) := by ring
    _ ≤ c*q^4*((2*p+r)*Q*P + Q^2*H + 2*M*P) := Nat.mul_le_mul_left _ cost
    _ = (2*p+r)*(c*q^4*Q*P) + Q^2*(c*q^4*H) + (2*q^4*P)*(c*M) := by ring
    _ ≤ (2*J+m)*(c*q^4*Q*P) + Q^2*(q*L*P) + (2*q^4*P)*(q^2*L) :=
      Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_left 2 parents) directions))
        (Nat.mul_le_mul_left _ high)) (Nat.mul_le_mul_left _ off)
    _ = _ := by ring

section Cubic

variable {F I M V K : Type} [Field F] [Fintype F] [Fintype I]
  [AddCommGroup M] [Module F M] [FiniteDimensional F M]
  [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Fintype V]
  [Field K] [Module F K] [Fintype K] {D : I → M} {T L : ℕ}

/-- Connect the general budget to concrete supports and actual parents.
The only remaining event estimate here is the displayed conditional cost.
The size of the two-claim sample space is Q * P. -/
theorem cubic_budget_of_cost (hL : ListBound F D T L) (hq : L < Fintype.card F)
    (hn : Fintype.card I - T < Fintype.card F)
    (hk : Fintype.card K = Fintype.card F ^ 3)
    (Y : I → V) (m : ℕ) (failure : Finset ((V →ₗ[F] K) × K)) :
    let q := Fintype.card F
    let c := q - (Fintype.card I - T)
    let J := (q * L) / c
    let Q := Fintype.card K
    let P := (maps F V K).card
    let N₁ := ((family (F := F) K D Y T).filter
      fun s => finrank F (resid F D Y s) = 1).card
    Q * failure.card ≤ (2 * (parentsAt F D Y T).card + m) * Q * P +
      Q^2 * (bad (F := F) K D Y T 2).card + 2 * N₁ * P →
    c*q^4*Q*failure.card ≤ ((2*J+m)*c*q^4*Q + L*q*Q^2 + 2*L*q^6) * P := by
  intro q c J Q P N₁ cost
  apply projection_budget_J cost (parents_card_le hL hq hn Y) (le_refl _)
  · have h := extension hL hq hn (a := 3) (by decide) hk Y 2
    rw [← Nat.mul_assoc, Nat.mul_comm _ L, ← Nat.mul_assoc] at h
    exact h
  · exact records hL hq hn Y K 1

end Cubic
end CST2
#print axioms CST2.cubic_budget_of_cost

#print axioms CST2.list_restrict
#print axioms CST2.parents_card_le
#print axioms CST2.projection_budget_J
