import LiftTest

/-!
Corollary 4.3, with the good anchor and code hypotheses from the paper.
Counting includes every possible projected message, even if the candidate
depends on the sampled projection and the batching coefficients.
-/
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

def failures (D : I → M) (Y : I → V) (T : ℕ) (q₀ : Query φ M) (q : C → Query φ M) :=
  ((maps K U K) ×ˢ univ).filter fun t => Failure D Y T q₀ q t.1 t.2

def high (φ : Chart F K V U) (D : I → M) (Y : I → V) (T : ℕ) :=
  (maps K U K).filter fun p => φ.res p ∈ bad (F := F) K D Y T 2

def wrong (D : I → M) (Y : I → V) (T : ℕ) (q₀ : Query φ M) (q : C → Query φ M) :=
  (parentsAt F D Y T).filter fun X => ¬ Matches q₀ q X

def through (D : I → M) (Y : I → V) (T : ℕ) (a : Query φ M) :=
  ((recordsOne φ D Y T).filter fun s => onLine φ D Y a s a.value).image (direction φ D Y)

def away (D : I → M) (Y : I → V) (T : ℕ) (a : Query φ M) :=
  (recordsOne φ D Y T).filter fun s => ¬ onLine φ D Y a s a.value

def charge (q₀ : Query φ M) (q : C → Query φ M) (X : M →ₗ[F] V) (W : Submodule K U) :=
  test W (q₀.err X) (fun i => (q i).err X)

omit [FiniteDimensional F V] [FiniteDimensional F M] [Fintype V] [Fintype F] in
theorem charge_mem {q₀ : Query φ M} {q : C → Query φ M} {X : M →ₗ[F] V}
    {W : Submodule K U} {p : U →ₗ[K] K} {a : C → K} {x : M →ₗ[F] K}
    (ht : Passed q₀ q p a x) (hx : x = (φ.res p).comp X) (hp : W ≤ LinearMap.ker p) :
    (p, a) ∈ charge q₀ q X W := by
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_ann.mpr hp, mem_univ _⟩,?_⟩
  simpa only [Passed, hx, Query.project] using ht

theorem cover (hL : ListBound F D T L) (hq : L < Fintype.card F)
    (Y : I → V) (q₀ : Query φ M) (q : C → Query φ M) (star : C) :
    failures D Y T q₀ q ⊆
      (((wrong D Y T q₀ q).biUnion (fun X => charge q₀ q X ⊥) ∪
        (high φ D Y T ×ˢ univ)) ∪
        (through D Y T (q star)).biUnion (fun W => ann K W ×ˢ univ)) ∪
        (away D Y T (q star)).biUnion (fun s => charge q₀ q (rep F D Y s) (direction φ D Y s)) := by
  rintro ⟨p,a⟩ h
  obtain ⟨x, ht, hpass, hno⟩ := (mem_filter.mp h).2
  let s := supp D (φ.res p ∘ Y) x
  change T ≤ s.card at ht
  by_cases hzero : finrank F (resid F D Y s) = 0
  · obtain ⟨X, ⟨hs,hx⟩, _⟩ := exact_lift hL hq ht hzero (p := φ.res p) (x := x) rfl
    have hw : X ∈ wrong D Y T q₀ q := by
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_maps X, hs.symm ▸ ht⟩,?_⟩
      exact fun hm => hno ⟨X,hs,hx,hm⟩
    exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_union.mpr
      (.inl (mem_biUnion.mpr ⟨X,hw,charge_mem hpass hx bot_le⟩))))))
  by_cases hone : finrank F (resid F D Y s) = 1
  · have hrec : s ∈ recordsOne φ D Y T :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ht,φ.res p,x,rfl⟩,hone⟩
    have hk : resid F D Y s ≤ LinearMap.ker (φ.res p) :=
      covers_kills (x := x) (p := φ.res p) (by exact Subset.rfl)
    have hp : direction φ D Y s ≤ LinearMap.ker p := by
      rw [direction, Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, ← φ.pair]
      exact hk (vector_spec hone).1
    by_cases hl : onLine φ D Y (q star) s (q star).value
    · have hm : direction φ D Y s ∈ through D Y T (q star) :=
        mem_image.mpr ⟨s,mem_filter.mpr ⟨hrec,hl⟩,rfl⟩
      exact mem_union.mpr (.inl (mem_union.mpr (.inr
        (mem_biUnion.mpr ⟨_,hm,mem_product.mpr ⟨mem_ann.mpr hp,mem_univ _⟩⟩))))
    · obtain ⟨R,hr,hrep⟩ := rep_spec Y hL hq ht
      have hx : x = (φ.res p).comp (rep F D Y s) := by
        rw [hrep]
        exact interp_unique (Y := Y) hr (by exact Subset.rfl)
      exact mem_union.mpr (.inr (mem_biUnion.mpr
        ⟨s,mem_filter.mpr ⟨hrec,hl⟩,charge_mem hpass hx hp⟩))
  · have hd : 2 ≤ finrank F (resid F D Y s) := by omega
    have hh : p ∈ high φ D Y T := mem_filter.mpr ⟨mem_maps p, mem_filter.mpr
      ⟨mem_maps _,x,ht,hd⟩⟩
    exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_union.mpr
      (.inr (mem_product.mpr ⟨hh,mem_univ _⟩))))))


theorem union_cost {R X : Type} [DecidableEq X] (S : Finset R) (f : R → Finset X) (q k : ℕ)
    (hf : ∀ i ∈ S, q * (f i).card ≤ k) :
    q * (S.biUnion f).card ≤ S.card * k := by
  apply le_trans (Nat.mul_le_mul_left q card_biUnion_le)
  rw [Finset.mul_sum]
  refine le_trans (sum_le_sum hf) ?_
  simp

omit [Fintype F] [Fintype V] [FiniteDimensional F M] in
theorem dir_est (Y : I → V) {s : Finset I} (hs : s ∈ recordsOne φ D Y T) :
    Fintype.card K * (ann K (direction φ D Y s)).card ≤ (maps K U K).card := by
  apply dir_cost
  intro hz
  exact (vector_spec (mem_filter.mp hs).2).2
    (φ.emb.injective (hz.trans φ.zero.symm))

set_option maxHeartbeats 1000000 in
theorem event_cost (hL : ListBound F D T L) (hq : L < Fintype.card F)
    (Y : I → V) (m : ℕ) (q₀ : Query φ M) (q : C → Query φ M) (star : C)
    (hg : Good φ D Y T m (q star)) :
    let Q := Fintype.card K
    let P := (maps K U K).card
    let A := Fintype.card (C → K)
    let N := (recordsOne φ D Y T).card
    let H := (bad (F := F) K D Y T 2).card
    Q * (Q * (failures D Y T q₀ q).card) ≤
      (2 * (parentsAt F D Y T).card + m) * Q * (P*A) + Q^2 * (H*A) + 2*N*(P*A) := by
  intro Q P A N H
  let α := (wrong D Y T q₀ q).biUnion (fun X => charge q₀ q X ⊥)
  let β := high φ D Y T ×ˢ (univ : Finset (C → K))
  let γ := (through D Y T (q star)).biUnion
    (fun W => ann K W ×ˢ (univ : Finset (C → K)))
  let δ := (away D Y T (q star)).biUnion
    (fun s => charge q₀ q (rep F D Y s) (direction φ D Y s))
  have ha : Q * α.card ≤ (parentsAt F D Y T).card * (2 * P * A) := by
    have hp : (wrong D Y T q₀ q).card ≤ (parentsAt F D Y T).card := card_filter_le _ _
    refine (union_cost (wrong D Y T q₀ q) (fun X => charge q₀ q X ⊥)
      Q (2*P*A) ?_).trans (Nat.mul_le_mul_right _ hp)
    intro X hX
    have hw := (mem_filter.mp hX).2
    have he : q₀.err X ∉ (⊥ : Submodule K U) ∨
        ∃ i, (q i).err X ∉ (⊥ : Submodule K U) := by
      by_contra! h
      apply hw
      simp only [Query.err, Submodule.mem_bot, sub_eq_zero] at h
      exact ⟨h.1.symm, fun i => (h.2 i).symm⟩
    have hbot : (ann K (⊥ : Submodule K U)).card ≤ P := card_filter_le _ _
    exact (test_cost star he).trans
      (Nat.mul_le_mul_right A (Nat.mul_le_mul_left 2 hbot))
  have hb : β.card ≤ H * A := by
    dsimp [β]
    rw [card_product,card_univ]
    apply Nat.mul_le_mul_right
    exact card_le_card_of_injOn φ.res (fun _ hp => (mem_filter.mp hp).2) φ.res.injective.injOn
  have hc : Q * γ.card ≤ m * (P*A) := by
    refine (union_cost (through D Y T (q star))
      (fun W => ann K W ×ˢ (univ : Finset (C → K))) Q (P*A) ?_).trans
      (Nat.mul_le_mul_right _ (hg (q star).value))
    intro W hW
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hW
    rw [card_product,card_univ,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (dir_est Y (mem_filter.mp hs).1)
  have hd : Q * Q * δ.card ≤ N * (2 * P * A) := by
    have hoff : (away D Y T (q star)).card ≤ N := card_filter_le _ _
    refine (union_cost (away D Y T (q star))
      (fun s => charge q₀ q (rep F D Y s) (direction φ D Y s)) (Q*Q) (2*P*A) ?_).trans
      (Nat.mul_le_mul_right _ hoff)
    intro s hs
    have ho := mem_filter.mp hs
    have hne : (q star).err (rep F D Y s) ∉ direction φ D Y s := ho.2
    rw [Nat.mul_assoc]
    apply le_trans (Nat.mul_le_mul_left Q (test_cost (A := q₀.err (rep F D Y s))
      (B := fun i => (q i).err (rep F D Y s)) star (.inr ⟨star,hne⟩)))
    rw [← Nat.mul_assoc, Nat.mul_left_comm Q 2]
    exact Nat.mul_le_mul_right A (Nat.mul_le_mul_left 2 (dir_est Y ho.1))
  have hcov : (failures D Y T q₀ q).card ≤ α.card+β.card+γ.card+δ.card := by
    refine (card_le_card (cover hL hq Y q₀ q star)).trans ?_
    refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    exact card_union_le _ _
  calc
    _ ≤ Q * (Q * (α.card+β.card+γ.card+δ.card)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcov)
    _ = Q*(Q*α.card) + Q^2*β.card + Q*(Q*γ.card) + Q*Q*δ.card := by ring
    _ ≤ _ := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_left Q ha) (Nat.mul_le_mul_left (Q^2) hb))
      (Nat.mul_le_mul_left Q hc)) hd).trans (by exact le_of_eq (by ring))


/-- Corollary 4.3 for any nonempty family of independent coefficients.
Q²*c*q^4 clears the denominators. P*A is the size of the sample space. -/
theorem anchored_projection (hL : ListBound F D T L) (hq : L < Fintype.card F)
    (hn : Fintype.card I - T < Fintype.card F)
    (hk : Fintype.card K = Fintype.card F ^ 3)
    (Y : I → V) (m : ℕ) (q₀ : Query φ M) (q : C → Query φ M) (star : C)
    (hg : Good φ D Y T m (q star)) :
    let qf := Fintype.card F
    let c := qf - (Fintype.card I - T)
    let J := (qf * L) / c
    let Q := Fintype.card K
    let P := (maps K U K).card
    let A := Fintype.card (C → K)
    c*qf^4*Q*(Q*(failures D Y T q₀ q).card) ≤
       ((2*J+m)*c*qf^4*Q + L*qf*Q^2 + 2*L*qf^6) * (P*A) := by
  intro qf c J Q P A
  have hc := event_cost hL hq Y m q₀ q star hg
  apply projection_budget_J hc (parents_card_le hL hq hn Y) (le_refl _)
  · have h := extension hL hq hn (a := 3) (by decide) hk Y 2
    have hobs : (maps F V K).card ≤ P :=
      card_le_card_of_injOn φ.res.symm (fun _ _ => mem_maps _) φ.res.symm.injective.injOn
    change c * (qf^4 * (bad (F := F) K D Y T 2).card) ≤
      qf * ((maps F V K).card * L) at h
    calc
      _ = c * (qf^4 * (bad (F := F) K D Y T 2).card) * A := by ring
      _ ≤ qf * (P * L) * A := Nat.mul_le_mul_right _
        (h.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hobs)))
      _ = _ := by ring
  · exact records hL hq hn Y K 1

end CST2.Lift
#print axioms CST2.Lift.anchored_projection
#print axioms CST2.Lift.union_cost
#print axioms CST2.Lift.dir_est
#print axioms CST2.Lift.event_cost

#print axioms CST2.Lift.charge_mem
#print axioms CST2.Lift.cover
