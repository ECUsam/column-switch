import Projection
import Mathlib.Data.Nat.Choose.Basic

/-! Scalar list bounds for simultaneous agreement (Section 3.1).
The target V may be an extension alphabet or a tuple of extension symbols,
viewed as a vector space over F. I indexes the present positions. -/

open Module Finset
open scoped Classical
noncomputable section
namespace CST2

variable {F M V : Type} [Field F] [Fintype F]
  [AddCommGroup M] [Module F M] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- Functionals identifying two distinct messages. -/
def pairCollisions (x y : M →ₗ[F] V) : Finset (V →ₗ[F] F) :=
  (maps F V F).filter fun p => p.comp x = p.comp y

theorem pairCollisions_bound {x y : M →ₗ[F] V} (h : x ≠ y) :
    Fintype.card F * (pairCollisions x y).card ≤ (maps F V F).card := by
  obtain ⟨v,hv⟩ : ∃ v, x v ≠ y v := by
    by_contra! he
    exact h (LinearMap.ext he)
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (dir_cost (sub_ne_zero.mpr hv))
  intro p hp
  apply mem_ann.mpr
  rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, map_sub, sub_eq_zero]
  exact LinearMap.congr_fun (mem_filter.mp hp).2 v

def listCollisions (S : Finset (M →ₗ[F] V)) : Finset (V →ₗ[F] F) :=
  (maps F V F).filter fun p => ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ p.comp x = p.comp y

/-- Count new pairs once on insertion, so there is no factor of two. -/
theorem listCollisions_bound (S : Finset (M →ₗ[F] V)) :
    Fintype.card F * (listCollisions S).card ≤ S.card.choose 2 * (maps F V F).card := by
  induction S using Finset.induction with
  | empty => simp [listCollisions]
  | @insert x S hx ih =>
    let B := S.biUnion (pairCollisions x)
    have hB : Fintype.card F * B.card ≤ S.card * (maps F V F).card := by
      apply le_trans (Nat.mul_le_mul_left _ (card_biUnion_le))
      rw [Finset.mul_sum]
      calc
        _ ≤ ∑ _y ∈ S, (maps F V F).card := by
          apply Finset.sum_le_sum
          intro y hy
          apply pairCollisions_bound
          exact fun e => hx (e.symm ▸ hy)
        _ = _ := by simp
    have hsub : listCollisions (insert x S) ⊆ B ∪ listCollisions S := by
      intro p hp
      obtain ⟨hm, a, ha, b, hb, hab, he⟩ := mem_filter.mp hp
      rcases mem_insert.mp ha with rfl|haS <;> rcases mem_insert.mp hb with rfl|hbS
      · exact (hab rfl).elim
      · exact mem_union.mpr (.inl (mem_biUnion.mpr ⟨b,hbS,mem_filter.mpr ⟨hm,he⟩⟩))
      · exact mem_union.mpr (.inl (mem_biUnion.mpr ⟨a,haS,mem_filter.mpr ⟨hm,he.symm⟩⟩))
      · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hm,a,haS,b,hbS,hab,he⟩))
    apply le_trans (Nat.mul_le_mul_left _ ((card_le_card hsub).trans (card_union_le _ _)))
    rw [Nat.mul_add, card_insert_of_notMem hx, Nat.choose_succ_succ', Nat.choose_one_right,
      Nat.add_mul]
    exact Nat.add_le_add hB ih

/-- A single functional can preserve distinctness throughout the list. -/
theorem separating_observation (S : Finset (M →ₗ[F] V))
    (h : S.card.choose 2 < Fintype.card F) :
    ∃ p : V →ₗ[F] F, Set.InjOn (fun x : M →ₗ[F] V => p.comp x) ↑S := by
  have hpos : 0 < (maps F V F).card := by rw [card_maps]; exact pow_pos Fintype.card_pos _
  have hsmall : (listCollisions S).card < (maps F V F).card := by
    by_contra! hle
    exact (Nat.mul_lt_mul_of_pos_right h hpos).not_ge
      ((Nat.mul_le_mul_left _ hle).trans (listCollisions_bound S))
  obtain ⟨p,hp,hgood⟩ := exists_mem_notMem_of_card_lt_card hsmall
  refine ⟨p, ?_⟩
  intro x hx y hy he
  by_contra hne
  exact hgood (mem_filter.mpr ⟨hp,x,hx,y,hy,hne,he⟩)

variable {I : Type} [Fintype I] [FiniteDimensional F M] {T L : ℕ} {D : I → M}

omit [Fintype F] [FiniteDimensional F M] [FiniteDimensional F V] in
/-- A simultaneous hit remains a hit for every scalar observation. -/
theorem observed_support (Y : I → V) (x : M →ₗ[F] V) (p : V →ₗ[F] F) :
    supp D Y x ⊆ supp D (p ∘ Y) (p.comp x) := by
  intro i hi
  exact mem_supp.mpr (congrArg p (mem_supp.mp hi))

/-- A non-strict scalar cap L passes to any finite-dimensional alphabet V
assuming that the number of pairs in an (L + 1)-element list is below q. -/
theorem interleaved_list (hL : ListBound F D T L)
    (hq : (L+1).choose 2 < Fintype.card F) (Y : I → V)
    (S : Finset (M →ₗ[F] V)) (hS : ∀ x ∈ S, T ≤ (supp D Y x).card) :
    S.card ≤ L := by
  by_contra! hlt
  obtain ⟨B,hB,hcard⟩ := Finset.exists_subset_card_eq (show L+1 ≤ S.card from hlt)
  obtain ⟨p,hp⟩ := separating_observation B (by rw [hcard]; exact hq)
  have hsub : B.image (fun x => p.comp x) ⊆
      (maps F M F).filter (fun x => T ≤ (supp D (p ∘ Y) x).card) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨mem_maps _, (hS x (hB hx)).trans
      (card_le_card (observed_support Y x p))⟩
  have h := (card_le_card hsub).trans (hL (p ∘ Y))
  rw [card_image_of_injOn hp, hcard] at h
  omega

/-- The paper's strict convention: a list of size strictly below L
only needs a separator for L elements. -/
theorem interleaved_strict (hL : ListBound F D T (L-1)) (hpos : 0 < L)
    (hq : L.choose 2 < Fintype.card F) (Y : I → V)
    (S : Finset (M →ₗ[F] V)) (hS : ∀ x ∈ S, T ≤ (supp D Y x).card) :
    S.card < L := by
  have hq' : (L-1+1).choose 2 < Fintype.card F := by
    rwa [Nat.sub_add_cancel hpos]
  have h := interleaved_list hL hq' Y S hS
  omega

end CST2

#print axioms CST2.pairCollisions_bound
#print axioms CST2.listCollisions_bound
#print axioms CST2.separating_observation
#print axioms CST2.observed_support
#print axioms CST2.interleaved_list
#print axioms CST2.interleaved_strict
