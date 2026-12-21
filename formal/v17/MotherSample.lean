import Sampling

/-! Two anchors can be tested by the same projection. For a rank-one
support the exceptional directions are precisely the ones meeting both
declared lines. On the complement one off-line coefficient gives a
pivot, chosen for this support before the random batch is sampled.
The batch itself and the cost per support are unchanged. -/
open Module Finset
open scoped Classical
noncomputable section
namespace CST2.MotherSample
open Lift

section General

variable {F I M V K U C : Type} [Field F] [Field K] [Module F K]
  [AddCommGroup M] [Module F M] [AddCommGroup V] [Module F V]
  [AddCommGroup U] [Module K U]
  [Fintype I] [Fintype C] [Fintype F] [Fintype K] [Fintype V]
  [FiniteDimensional F M] [FiniteDimensional F V] [FiniteDimensional K U]
  {φ : Chart F K V U} {T L : ℕ} {D : I → M}

def GoodBoth (φ : Chart F K V U) (D : I → M) (Y : I → V) (T m : ℕ)
    (a b : Query φ M) : Prop :=
  ∀ y z, (((recordsOne φ D Y T).filter fun s =>
    onLine φ D Y a s y ∧ onLine φ D Y b s z).image (direction φ D Y)).card ≤ m

def throughBoth (D : I → M) (Y : I → V) (T : ℕ) (a b : Query φ M) :=
  ((recordsOne φ D Y T).filter fun s =>
    onLine φ D Y a s a.value ∧ onLine φ D Y b s b.value).image (direction φ D Y)

def awayEither (D : I → M) (Y : I → V) (T : ℕ) (a b : Query φ M) :=
  (recordsOne φ D Y T).filter fun s =>
    ¬ (onLine φ D Y a s a.value ∧ onLine φ D Y b s b.value)

theorem coverBoth (hL : ListBound F D T L) (hq : L < Fintype.card F)
    (Y : I → V) (q₀ : Query φ M) (q : C → Query φ M) (i j : C) :
    failures D Y T q₀ q ⊆
      (((wrong D Y T q₀ q).biUnion (fun X => charge q₀ q X ⊥) ∪
        (high φ D Y T ×ˢ univ)) ∪
        (throughBoth D Y T (q i) (q j)).biUnion (fun W => ann K W ×ˢ univ)) ∪
        (awayEither D Y T (q i) (q j)).biUnion (fun s => charge q₀ q (rep F D Y s) (direction φ D Y s)) := by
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
    by_cases hl : onLine φ D Y (q i) s (q i).value ∧ onLine φ D Y (q j) s (q j).value
    · have hm : direction φ D Y s ∈ throughBoth D Y T (q i) (q j) :=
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


set_option maxHeartbeats 1000000 in
theorem event_cost_both (hL : ListBound F D T L) (hq : L < Fintype.card F)
    (Y : I → V) (m : ℕ) (q₀ : Query φ M) (q : C → Query φ M) (i j : C)
    (hg : GoodBoth φ D Y T m (q i) (q j)) :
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
  let γ := (throughBoth D Y T (q i) (q j)).biUnion
    (fun W => ann K W ×ˢ (univ : Finset (C → K)))
  let δ := (awayEither D Y T (q i) (q j)).biUnion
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
    exact (test_cost i he).trans
      (Nat.mul_le_mul_right A (Nat.mul_le_mul_left 2 hbot))
  have hb : β.card ≤ H * A := by
    dsimp [β]
    rw [card_product,card_univ]
    apply Nat.mul_le_mul_right
    exact card_le_card_of_injOn φ.res (fun _ hp => (mem_filter.mp hp).2) φ.res.injective.injOn
  have hc : Q * γ.card ≤ m * (P*A) := by
    refine (union_cost (throughBoth D Y T (q i) (q j))
      (fun W => ann K W ×ˢ (univ : Finset (C → K))) Q (P*A) ?_).trans
      (Nat.mul_le_mul_right _ (hg (q i).value (q j).value))
    intro W hW
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hW
    rw [card_product,card_univ,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (dir_est Y (mem_filter.mp hs).1)
  have hd : Q * Q * δ.card ≤ N * (2 * P * A) := by
    have hoff : (awayEither D Y T (q i) (q j)).card ≤ N := card_filter_le _ _
    refine (union_cost (awayEither D Y T (q i) (q j))
      (fun s => charge q₀ q (rep F D Y s) (direction φ D Y s)) (Q*Q) (2*P*A) ?_).trans
      (Nat.mul_le_mul_right _ hoff)
    intro s hs
    have ho := mem_filter.mp hs
    have hne : ∃ k, (q k).err (rep F D Y s) ∉ direction φ D Y s := by
      by_cases hi : onLine φ D Y (q i) s (q i).value
      · exact ⟨j,fun hj => ho.2 ⟨hi,hj⟩⟩
      · exact ⟨i,hi⟩
    rw [Nat.mul_assoc]
    apply le_trans (Nat.mul_le_mul_left Q (test_cost (A := q₀.err (rep F D Y s))
      (B := fun i => (q i).err (rep F D Y s)) i (.inr hne)))
    rw [← Nat.mul_assoc, Nat.mul_left_comm Q 2]
    exact Nat.mul_le_mul_right A (Nat.mul_le_mul_left 2 (dir_est Y ho.1))
  have hcov : (failures D Y T q₀ q).card ≤ α.card+β.card+γ.card+δ.card := by
    refine (card_le_card (coverBoth hL hq Y q₀ q i j)).trans ?_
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


/-- Uniform projection and batching, after fixing two anchors and the claims.
The left-hand side is the bad count times c*q^4*Q². The sample space has
P*A elements. No division is used. -/
theorem nominal_both {n : ℕ} (hL : ListBound F D T L) (hq : L < Fintype.card F)
    (hsize : Fintype.card I ≤ n) (hn : n - T < Fintype.card F)
    (hk : Fintype.card K = Fintype.card F ^ 3)
    (Y : I → V) (m : ℕ) (q₀ : Query φ M) (q : C → Query φ M) (i j : C)
    (hg : GoodBoth φ D Y T m (q i) (q j)) :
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
  have hc := event_cost_both hL hq Y m q₀ q i j hg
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

end General

open Coordinates

variable {F K B I C N : Type} [Field F] [Field K] [Algebra F K]
  [Fintype K] [Fintype B] [Fintype C] [Fintype N]
  {D : N → I → F} {T L : ℕ}

variable [Fintype F] [Fintype I]

/-- Corollary 4.3 over uniform independent vectors in the extension field.
The fixed term q₀ may be the empty query. Both anchors lie among the
independently sampled coefficients indexed by C. -/
theorem sample_bound {n : ℕ}
    (hL : ListBound F D T L) (hq : L < Fintype.card F)
    (hsize : Fintype.card N ≤ n) (hn : n - T < Fintype.card F)
    (hk : Fintype.card K = Fintype.card F ^ 3)
    (Y : N → B → F) (m : ℕ)
    (q₀ : Lift.Query (chart F K B) (I → F))
    (q : C → Lift.Query (chart F K B) (I → F)) (i j : C)
    (hg : GoodBoth (chart F K B) D Y T m (q i) (q j)) :
    let qf := Fintype.card F
    let c := qf - (n - T)
    let J := (qf * L) / c
    let Q := Fintype.card K
    c*qf^4*Q*(Q*(sampleFailures D Y T q₀ q).card) ≤
       ((2*J+m)*c*qf^4*Q + L*qf*Q^2 + 2*L*qf^6) * Fintype.card ((B → K) × (C → K)) := by
  intro qf c J Q
  have hP : (maps K (B → K) K).card = Fintype.card (B → K) := by
    rw [card_maps, Module.finrank_pi, Fintype.card_fun]
  rw [sample_failures_card, Fintype.card_prod, ← hP]
  exact nominal_both hL hq hsize hn hk Y m q₀ q i j hg

end CST2.MotherSample
#print axioms CST2.MotherSample.coverBoth
#print axioms CST2.MotherSample.event_cost_both
#print axioms CST2.MotherSample.nominal_both
#print axioms CST2.MotherSample.sample_bound
