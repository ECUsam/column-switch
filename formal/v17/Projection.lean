import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
open Module Finset
open scoped Classical

/-!
  CST2. Exact support projection geometry, finite cardinal form.
  Lean v4.36.0 / mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
  All sums below are over finite sets, and all inequalities use natural numbers.
-/
set_option maxHeartbeats 1200000
noncomputable section
namespace CST2

section Counts

variable (F V K : Type) [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [AddCommGroup K] [Module F K] [Fintype K]

/-- Uniform space of all linear observations, including zero. -/
def maps : Finset (V →ₗ[F] K) :=
  univ.map ((finBasis F V).constr F (M' := K)).toEquiv.toEmbedding

variable {F V K}

@[simp] theorem mem_maps (p : V →ₗ[F] K) : p ∈ maps F V K := by
  let e := ((finBasis F V).constr F (M' := K)).toEquiv
  exact mem_map.mpr ⟨e.symm p, mem_univ _, e.apply_symm_apply p⟩

theorem card_maps : (maps F V K).card = Fintype.card K ^ finrank F V := by
  simp [maps]

variable (K)
/-- A set of observations vanishing on a residual space. -/
def ann (W : Submodule F V) : Finset (V →ₗ[F] K) :=
  (maps F V K).filter fun p => W ≤ LinearMap.ker p

variable {K}

@[simp] theorem mem_ann {p : V →ₗ[F] K} {W : Submodule F V} :
    p ∈ ann K W ↔ W ≤ LinearMap.ker p := by
  simp [ann]

theorem card_ann (W : Submodule F V) :
    (ann K W).card = Fintype.card K ^ (finrank F V - finrank F W) := by
  let e : (V ⧸ W →ₗ[F] K) ↪ (V →ₗ[F] K) :=
    ⟨fun f => f.comp W.mkQ, by
      intro f g h
      apply LinearMap.ext
      intro x
      obtain ⟨v,rfl⟩ := W.mkQ_surjective x
      exact LinearMap.congr_fun h v⟩
  have hmap : ann K W = (maps F (V ⧸ W) K).map e := by
    ext p
    rw [mem_ann, mem_map]
    constructor
    · intro hp
      refine ⟨W.liftQ p hp, mem_maps _, ?_⟩
      exact LinearMap.ext fun _ => rfl
    · rintro ⟨f,_,rfl⟩
      intro x hx
      change f (W.mkQ x) = 0
      have h : x ∈ LinearMap.ker W.mkQ := by
        rwa [Submodule.ker_mkQ]
      rw [LinearMap.mem_ker] at h
      rw [h, map_zero]
  have hdim := W.finrank_quotient_add_finrank
  rw [hmap, card_map, card_maps]
  congr 1
  omega

/-- Excluding a vector from the subspace gives a full extra q factor. -/
theorem outside_penalty {W : Submodule F V} {v : V} (hv : v ∉ W) :
    Fintype.card K * (ann K (W ⊔ Submodule.span F {v})).card ≤
      (ann K W).card := by
  let U := W ⊔ Submodule.span F {v}
  have hlt : W < U := by
    refine lt_of_le_not_ge le_sup_left ?_
    intro h
    apply hv
    apply h
    exact (show Submodule.span F {v} ≤ U from le_sup_right)
      (Submodule.subset_span (Set.mem_singleton v))
  have ha := Submodule.finrank_lt_finrank_of_lt hlt
  have hb := U.finrank_le
  change Fintype.card K * (ann K U).card ≤ _
  rw [card_ann, card_ann, ← pow_succ']
  exact Nat.pow_le_pow_right Fintype.card_pos (by omega)

end Counts

section Supports

variable {F I M V K : Type} [Field F] [Fintype I]
  [AddCommGroup M] [Module F M] [AddCommGroup V] [Module F V]
  [AddCommGroup K] [Module F K]

/-- The index type consists of the available columns; missing columns are absent. -/
def supp (D : I → M) (y : I → K) (x : M →ₗ[F] K) : Finset I :=
  univ.filter (fun i => x (D i) = y i)

@[simp] theorem mem_supp {D : I → M} {y : I → K} {x : M →ₗ[F] K} {i : I} :
    i ∈ supp D y x ↔ x (D i) = y i := by simp [supp]

def pack (F : Type) [Field F] {U : Type} [AddCommGroup U] [Module F U]
    (R : I → U) (s : Finset I) : (↥s →₀ F) →ₗ[F] U :=
  Finsupp.linearCombination F (fun i : ↥s => R i)

/-- WS = YS ker DSᵀ. -/
def resid (F : Type) [Field F] {U B : Type}
    [AddCommGroup U] [Module F U] [AddCommGroup B] [Module F B]
    (D : I → U) (Y : I → B) (s : Finset I) : Submodule F B :=
  (LinearMap.ker (pack F D s)).map (pack F Y s)

variable {D : I → M} {Y : I → V} {s : Finset I}

/-- Equality on columns equals equality of the two maps on formal combinations. -/
theorem covers_iff {p : V →ₗ[F] K} {x : M →ₗ[F] K} :
    s ⊆ supp D (p ∘ Y) x ↔ x.comp (pack F D s) = p.comp (pack F Y s) := by
  constructor
  · intro h
    apply Finsupp.lhom_ext
    intro i b
    have hi := mem_supp.mp (h i.property)
    simp [pack, Finsupp.linearCombination_single, hi, Function.comp_apply]
  · intro h i hi
    have H := LinearMap.congr_fun h (Finsupp.single (⟨i,hi⟩ : ↥s) 1)
    simpa [pack, Finsupp.linearCombination_single] using H

/-- Any matching projection annihilates WS. -/
theorem covers_kills {p : V →ₗ[F] K} {x : M →ₗ[F] K}
    (h : s ⊆ supp D (p ∘ Y) x) : resid F D Y s ≤ LinearMap.ker p := by
  rintro v ⟨c,hc,rfl⟩
  change pack F D s c = 0 at hc
  rw [LinearMap.mem_ker]
  change (p.comp (pack F Y s)) c = _
  rw [← covers_iff.mp h, LinearMap.comp_apply, hc, map_zero]

variable {R : M →ₗ[F] (↥s →₀ F)}
/-- An interpolant from any linear right inverse of DSᵀ. -/
theorem interp_unique (hr : (pack F D s).comp R = LinearMap.id)
    {p : V →ₗ[F] K} {x : M →ₗ[F] K} (h : s ⊆ supp D (p ∘ Y) x) :
    x = p.comp ((pack F Y s).comp R) := by
  apply LinearMap.ext
  intro v
  have e := LinearMap.congr_fun (covers_iff.mp h) (R v)
  have er : pack F D s (R v) = v := LinearMap.congr_fun hr v
  simp only [LinearMap.comp_apply, er] at e
  exact e

theorem interp_covers (hr : (pack F D s).comp R = LinearMap.id)
    {p : V →ₗ[F] K} (hp : resid F D Y s ≤ LinearMap.ker p) :
    s ⊆ supp D (p ∘ Y) (p.comp ((pack F Y s).comp R)) := by
  rw [covers_iff]
  apply LinearMap.ext
  intro c
  let u := R (pack F D s c) - c
  have hu : u ∈ LinearMap.ker (pack F D s) := by
    have er : pack F D s (R (pack F D s c)) = pack F D s c :=
      LinearMap.congr_fun hr _
    rw [LinearMap.mem_ker]
    simp [u, er]
  have hv := hp (show pack F Y s u ∈ resid F D Y s from ⟨u,hu,rfl⟩)
  rw [LinearMap.mem_ker] at hv
  simpa only [u, map_sub, sub_eq_zero, LinearMap.comp_apply] using hv

/-- An exact witness rules out any outside residual already in WS. -/
theorem residual_outside (hr : (pack F D s).comp R = LinearMap.id)
    {p : V →ₗ[F] K} {x : M →ₗ[F] K} (hs : supp D (p ∘ Y) x = s)
    {i : I} (hi : i ∉ s) :
    Y i - (pack F Y s) (R (D i)) ∉ resid F D Y s := by
  intro hm
  have h : s ⊆ supp D (p ∘ Y) x := hs.ge
  have hv := covers_kills h hm
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hv
  apply hi
  rw [← hs, mem_supp, interp_unique hr h]
  exact hv.symm


variable [Fintype F] [FiniteDimensional F M] [FiniteDimensional F V]
  {T L : ℕ}

/-- Worst-case scalar near-list hypothesis. -/
def ListBound (F : Type) [Field F] [Fintype F] {A : Type}
    [AddCommGroup A] [Module F A] [FiniteDimensional F A]
    (D : I → A) (T L : ℕ) : Prop :=
  ∀ y : I → F, ((maps F A F).filter (fun x => T ≤ (supp D y x).card)).card ≤ L

/-- A near-list bound below q forces every T-submatrix to have full column rank. -/
theorem list_rank (hL : ListBound F D T L) (hq : L < Fintype.card F)
    (hs : T ≤ s.card) : LinearMap.range (pack F D s) = ⊤ := by
  let W := LinearMap.range (pack F D s)
  have hsub : ann F W ⊆ (maps F M F).filter (fun x => T ≤ (supp D (fun _ => 0) x).card) := by
    intro x hx
    refine mem_filter.mpr ⟨mem_maps x, hs.trans (card_le_card ?_)⟩
    intro i hi
    apply mem_supp.mpr
    apply mem_ann.mp hx
    exact ⟨Finsupp.single (⟨i,hi⟩ : ↥s) 1, by simp [pack, Finsupp.linearCombination_single]⟩
  have hc := (card_le_card hsub).trans (hL (fun _ => 0))
  rw [card_ann] at hc
  by_contra hne
  have hr := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
  rw [finrank_top] at hr
  have hi : 1 ≤ finrank F M - finrank F W := by unfold W; omega
  have hc' := Nat.pow_le_pow_right (Fintype.card_pos (α := F)) hi
  rw [pow_one] at hc'
  exact hq.not_ge (hc'.trans hc)

/-- The exact base projection event. -/
def exactAt (D : I → M) (Y : I → V) (s : Finset I) (p : V →ₗ[F] K) : Prop :=
  ∃ x : M →ₗ[F] K, supp D (p ∘ Y) x = s

/-- Exact lifting to an unchanged support when the residual subspace vanishes. -/
theorem exact_lift (hL : ListBound F D T L) (hq : L < Fintype.card F)
    (hs : T ≤ s.card) (hz : finrank F (resid F D Y s) = 0)
    {p : V →ₗ[F] K} {x : M →ₗ[F] K} (he : supp D (p ∘ Y) x = s) :
    ∃! X : M →ₗ[F] V, supp D Y X = s ∧ x = p.comp X := by
  obtain ⟨R, hr⟩ := LinearMap.exists_rightInverse_of_surjective _ (list_rank hL hq hs)
  let X := (pack F Y s).comp R
  have hx : x = p.comp X := interp_unique hr he.ge
  have hi : resid F D Y s ≤ LinearMap.ker (LinearMap.id : V →ₗ[F] V) :=
    (Submodule.finrank_eq_zero.mp hz).le.trans bot_le
  have hsub : s ⊆ supp D Y X := interp_covers hr hi
  have hsup : supp D Y X ⊆ s := by
    intro i h
    rw [← he, mem_supp, hx]
    exact congrArg p (mem_supp.mp h)
  refine ⟨X, ⟨Subset.antisymm hsup hsub, hx⟩, ?_⟩
  intro X' h
  exact interp_unique (p := LinearMap.id) hr h.1.ge

/-- Raw cardinal form of the per-support lower bound σ q^(-d). -/
theorem exact_lower (hL : ListBound F D T L) (hq : L < Fintype.card F)
    (_hn : Fintype.card I - T < Fintype.card F)
    (hs : T ≤ s.card) {p : V →ₗ[F] K} (hw : exactAt D Y s p) :
    (Fintype.card F - (Fintype.card I - T)) * (ann F (resid F D Y s)).card ≤
      Fintype.card F * ((maps F V F).filter (fun v => exactAt D Y s v)).card := by
  obtain ⟨x,hx⟩ := hw
  obtain ⟨R,hr⟩ := LinearMap.exists_rightInverse_of_surjective _ (list_rank hL hq hs)
  let W := resid F D Y s
  let r := fun i => Y i - pack F Y s (R (D i))
  let E := fun i => ann F (W ⊔ Submodule.span F {r i})
  let J := (univ : Finset I) \ s
  let A := ann F W
  let B := (maps F V F).filter (fun v => exactAt D Y s v)
  let q := Fintype.card F
  have hcov : A ⊆ B ∪ J.biUnion E := by
    intro v hv
    have hinter := interp_covers hr (mem_ann.mp hv)
    by_cases hrev : supp D (v ∘ Y) (v.comp ((pack F Y s).comp R)) ⊆ s
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_maps _, _, Subset.antisymm hrev hinter⟩))
    obtain ⟨i,hi,his⟩ := Finset.not_subset.mp hrev
    refine mem_union.mpr (.inr (mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨mem_univ _,his⟩,?_⟩))
    apply mem_ann.mpr
    refine sup_le (mem_ann.mp hv) (Submodule.span_le.mpr ?_)
    intro x hx
    have hx' : x = r i := hx
    subst x
    change v (Y i - pack F Y s (R (D i))) = 0
    exact (map_sub _ _ _).trans (sub_eq_zero.mpr (mem_supp.mp hi).symm)
  have hcost : q * (J.biUnion E).card ≤ (Fintype.card I - T) * A.card := by
    calc
      _ ≤ q * ∑ i ∈ J, (E i).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ i ∈ J, q * (E i).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _i ∈ J, A.card := by
        refine sum_le_sum fun i hi => ?_
        exact outside_penalty (K := F) (residual_outside hr hx (mem_sdiff.mp hi).2)
      _ = J.card * A.card := by simp
      _ ≤ _ := by
        apply Nat.mul_le_mul_right
        dsimp [J]
        rw [card_sdiff_of_subset (subset_univ s), card_univ]
        omega
  have h' := Nat.mul_le_mul_left q ((card_le_card hcov).trans (card_union_le B (J.biUnion E)))
  rw [Nat.mul_add] at h'
  change (q - (Fintype.card I - T)) * A.card ≤ q * B.card
  rw [Nat.sub_mul]
  omega


/-- All exact supports with at least T columns, realized over the challenge alphabet K. -/
def family (K : Type) [AddCommGroup K] [Module F K]
    (D : I → M) (Y : I → V) (T : ℕ) : Finset (Finset I) :=
  univ.filter fun s => T ≤ s.card ∧ ∃ p : V →ₗ[F] K, exactAt D Y s p

/-- Double counting works for any family of distinct sufficiently large supports. -/
theorem total_exact (hL : ListBound F D T L) (S : Finset (Finset I))
    (hS : ∀ s ∈ S, T ≤ s.card) (Y : I → V) :
    ∑ s ∈ S, ((maps F V F).filter (fun p => exactAt D Y s p)).card ≤
      (maps F V F).card * L := by
  have pointwise (p : V →ₗ[F] F) : (S.filter fun s => exactAt D Y s p).card ≤ L := by
    let rows := (maps F M F).filter fun x => T ≤ (supp D (p ∘ Y) x).card
    have sub : (S.filter fun s => exactAt D Y s p) ⊆ rows.image (supp D (p ∘ Y)) := by
      intro s hs
      obtain ⟨hmem, x, he⟩ := mem_filter.mp hs
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_maps x,he.symm ▸ hS s hmem⟩,he⟩
    exact (card_le_card sub).trans (card_image_le.trans (hL _))
  calc
    _ = ∑ s ∈ S, ∑ p ∈ maps F V F, if exactAt D Y s p then 1 else 0 := by
      simp only [Finset.sum_boole, Nat.cast_id]
    _ = ∑ p ∈ maps F V F, ∑ s ∈ S, if exactAt D Y s p then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ _p ∈ maps F V F, L := by
      refine sum_le_sum fun p _ => ?_
      simpa only [Finset.sum_boole, Nat.cast_id] using pointwise p
    _ = _ := by simp

/-- Theorem 1, after multiplication by q^(B+1), where B = dim V.
The support family can depend on the extension field K. -/
theorem weighted (hL : ListBound F D T L) (hq : L < Fintype.card F)
    (hn : Fintype.card I - T < Fintype.card F)
    (Y : I → V) (K : Type) [AddCommGroup K] [Module F K] :
    (Fintype.card F - (Fintype.card I - T)) *
      (∑ s ∈ family (F := F) K D Y T, Fintype.card F ^ (finrank F V - finrank F (resid F D Y s)))
      ≤ Fintype.card F * (Fintype.card F ^ finrank F V * L) := by
  let S := family (F := F) K D Y T
  have hS : ∀ s ∈ S, T ≤ s.card := fun _ hs => (mem_filter.mp hs).2.1
  rw [Finset.mul_sum, ← card_maps (V := V) (K := F) (F := F)]
  refine le_trans ?_ (Nat.mul_le_mul_left _ (total_exact hL S hS Y))
  rw [Finset.mul_sum]
  refine sum_le_sum fun s hs => ?_
  obtain ⟨p,hp⟩ := (mem_filter.mp hs).2.2
  simpa only [card_ann] using exact_lower hL hq hn (hS s hs) hp

/-- The adaptive bad event. No projection or message is fixed before sampling. -/
def bad (K : Type) [AddCommGroup K] [Module F K] [Fintype K]
    (D : I → M) (Y : I → V) (T e : ℕ) : Finset (V →ₗ[F] K) :=
  (maps F V K).filter fun p => ∃ x : M →ₗ[F] K,
    T ≤ (supp D (p ∘ Y) x).card ∧ e ≤ finrank F (resid F D Y (supp D (p ∘ Y) x))

private theorem exponent_bound {a q b d e : ℕ} (ha : 1 ≤ a) (hq : 0 < q)
    (hed : e ≤ d) (hdb : d ≤ b) :
    q^((a-1)*e) * (q^a)^(b-d) ≤ q^((a-1)*b) * q^(b-d) := by
  rw [← pow_mul, ← pow_add, ← pow_add]
  apply Nat.pow_le_pow_right hq
  have h := Nat.mul_le_mul_left (a-1) hed
  have hb : (a-1)*d + a*(b-d) = (a-1)*b+(b-d) := by
    conv_lhs => rhs; lhs; rw [show a = (a-1)+1 by omega]
    rw [Nat.add_mul, one_mul, ← Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_of_le hdb]
  omega

/-- Theorem 2, after clearing all denominators.
K may be any F-vector space with q^a elements. -/
theorem extension [Fintype K] (hL : ListBound F D T L) (hq : L < Fintype.card F)
    (hn : Fintype.card I - T < Fintype.card F)
    {a : ℕ} (ha : 1 ≤ a) (hk : Fintype.card K = Fintype.card F ^ a)
    (Y : I → V) (e : ℕ) :
    (Fintype.card F - (Fintype.card I - T)) *
      (Fintype.card F^((a-1)*e) * (bad (F := F) K D Y T e).card)
      ≤ Fintype.card F * ((maps F V K).card * L) := by
  let q := Fintype.card F
  let b := finrank F V
  let c := q - (Fintype.card I - T)
  let S := family (F := F) K D Y T
  let H := S.filter fun s => e ≤ finrank F (resid F D Y s)
  let A := fun s => ann K (resid F D Y s)
  let w := fun s => q^(b-finrank F (resid F D Y s))
  have hsub : bad (F := F) K D Y T e ⊆ H.biUnion A := by
    intro p hp
    obtain ⟨x,hs,he⟩ := (mem_filter.mp hp).2
    refine mem_biUnion.mpr ⟨supp D (p ∘ Y) x, mem_filter.mpr ⟨?_,he⟩, ?_⟩
    · exact mem_filter.mpr ⟨mem_univ _, hs, p, x, rfl⟩
    · exact mem_ann.mpr (covers_kills (x := x) (Subset.refl _))
  have hb : q^((a-1)*e) * (bad (F := F) K D Y T e).card ≤
      q^((a-1)*b) * ∑ s ∈ S, w s := by
    refine le_trans (Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_biUnion_le)) ?_
    refine le_trans ?_ (Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (show H ⊆ S from filter_subset _ S)))
    rw [Finset.mul_sum, Finset.mul_sum]
    refine sum_le_sum fun s hs => ?_
    dsimp [A,w]
    rw [card_ann, hk]
    exact exponent_bound ha Fintype.card_pos (mem_filter.mp hs).2 (Submodule.finrank_le _)
  refine le_trans (Nat.mul_le_mul_left c hb) ?_
  rw [mul_left_comm]
  refine le_trans (Nat.mul_le_mul_left _ (weighted hL hq hn Y K)) ?_
  rw [card_maps,hk,← pow_mul]
  have he : a * b = (a-1)*b+b := by rw [← Nat.succ_mul, show (a-1).succ = a by omega]
  change q^((a-1)*b) * (q * (q^b * L)) ≤ q * (q^(a*b) * L)
  rw [he,pow_add]
  exact le_of_eq (by ring)


/-- Cardinality of the records of a given residual dimension. -/
theorem records (hL : ListBound F D T L) (hq : L < Fintype.card F)
    (hn : Fintype.card I - T < Fintype.card F)
    (Y : I → V) (K : Type) [AddCommGroup K] [Module F K] (d : ℕ) :
    (Fintype.card F - (Fintype.card I - T)) *
      ((family (F := F) K D Y T).filter fun s => finrank F (resid F D Y s) = d).card ≤
      Fintype.card F ^ (d+1) * L := by
  let S := family (F := F) K D Y T
  let H := S.filter fun s => finrank F (resid F D Y s) = d
  let q := Fintype.card F
  let b := finrank F V
  let c := q - (Fintype.card I - T)
  let w := fun s => q^(b-finrank F (resid F D Y s))
  have he : H.card * q^b ≤ q^d * (∑ s ∈ S, w s) := by
    refine le_trans ?_ (Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset
      (show H ⊆ S from filter_subset _ S)))
    rw [Finset.mul_sum]
    have hu : ∑ s ∈ H, q^d * w s = ∑ _s ∈ H, q^b := by
      refine sum_congr rfl fun s hs => ?_
      have hd := (mem_filter.mp hs).2
      dsimp [w]
      rw [← hd,← pow_add,Nat.add_sub_of_le (Submodule.finrank_le _)]
    rw [hu]
    simp
  have hz : 0 < q^b := pow_pos Fintype.card_pos _
  apply Nat.le_of_mul_le_mul_right _ hz
  change c * H.card * q^b ≤ q^(d+1)*L*q^b
  rw [Nat.mul_assoc]
  refine le_trans (Nat.mul_le_mul_left c he) ?_
  rw [mul_left_comm]
  refine le_trans (Nat.mul_le_mul_left _ (weighted hL hq hn Y K)) ?_
  change q^d * (q*(q^b*L)) ≤ q^(d+1)*L*q^b
  rw [pow_succ]
  exact le_of_eq (by ring)

/-- The rounding needed by the parent-list union bound. -/
theorem parent_cap (hL : ListBound F D T L) (hq : L < Fintype.card F)
    (hn : Fintype.card I - T < Fintype.card F)
    (hc : (L+1)*(Fintype.card I - T) < Fintype.card F)
    (Y : I → V) (K : Type) [AddCommGroup K] [Module F K] :
    ((family (F := F) K D Y T).filter fun s => finrank F (resid F D Y s) = 0).card ≤ L := by
  have h := records hL hq hn Y K 0
  rw [show 0+1 = (1:ℕ) by rfl,pow_one] at h
  by_contra hbad
  have hx := (Nat.mul_le_mul_left _ (Nat.lt_of_not_ge hbad)).trans h
  rw [Nat.sub_mul, Nat.mul_comm (Fintype.card I - T), Nat.mul_succ] at hx
  change L.succ*(Fintype.card I-T) < Fintype.card F at hc
  omega

end Supports

section Anchored

variable {K U : Type} [Field K] [Fintype K] [AddCommGroup U] [Module K U]
  [FiniteDimensional K U]

/-- An anchored row equation restricted to a projection annihilator. -/
def rowTest (W : Submodule K U) (A B : U) : Finset ((U →ₗ[K] K) × K) :=
  ((ann K W) ×ˢ univ).filter (fun t => t.1 A + t.2 * t.1 B = 0)

/-- Both cases of the two-stage test: at most one scalar unless p B vanishes;
the exceptional projections cost at most one further unit. -/
theorem rowTest_bound {W : Submodule K U} {A B : U} (h : A ∉ W ∨ B ∉ W) :
    (rowTest W A B).card ≤ 2 * (ann K W).card := by
  by_cases hb : B ∈ W
  · have ha := h.resolve_right (not_not.mpr hb)
    have hsub : rowTest W A B ⊆ (ann K (W ⊔ Submodule.span K {A})) ×ˢ (univ : Finset K) := by
      rintro ⟨p,b⟩ ht
      obtain ⟨hmem,he⟩ := mem_filter.mp ht
      have hp := mem_ann.mp (mem_product.mp hmem).1
      have hpb : p B = 0 := hp hb
      have hpa : p A = 0 := by simpa only [hpb, mul_zero, add_zero] using he
      refine mem_product.mpr ⟨mem_ann.mpr (sup_le hp (Submodule.span_le.mpr ?_)),mem_univ _⟩
      intro u hu
      have hu' : u = A := hu
      subst u
      exact hpa
    have hc := card_le_card hsub
    rw [card_product,card_univ,Nat.mul_comm] at hc
    have hm := hc.trans (outside_penalty (K := K) ha)
    omega
  · let E := (ann K (W ⊔ Submodule.span K {B})) ×ˢ (univ : Finset K)
    have hec : E.card ≤ (ann K W).card := by
      dsimp [E]
      rw [card_product,card_univ,Nat.mul_comm]
      exact outside_penalty hb
    let f := fun p : U →ₗ[K] K => (p, -(p A) / p B)
    have hsub : rowTest W A B ⊆ E ∪ (ann K W).image f := by
      rintro ⟨p,b⟩ ht
      obtain ⟨hmem,he⟩ := mem_filter.mp ht
      have hp : p ∈ ann K W := (mem_product.mp hmem).1
      by_cases hpb : p B = 0
      · refine mem_union.mpr (.inl (mem_product.mpr ⟨mem_ann.mpr ?_,mem_univ _⟩))
        refine sup_le (mem_ann.mp hp) (Submodule.span_le.mpr ?_)
        intro u hu
        have hu' : u = B := hu
        subst u
        exact hpb
      · refine mem_union.mpr (.inr (mem_image.mpr ⟨p,hp,?_⟩))
        have hsolve : b = -(p A) / p B := by
          apply (eq_div_iff hpb).mpr
          rw [eq_neg_iff_add_eq_zero]
          exact (add_comm _ _).trans he
        exact Prod.ext rfl hsolve.symm
    have hc := (card_le_card hsub).trans (card_union_le E ((ann K W).image f))
    have hf : ((ann K W).image f).card ≤ (ann K W).card := card_image_le
    omega

theorem dir_cost {v : U} (hv : v ≠ 0) :
    Fintype.card K * (ann K (Submodule.span K {v})).card ≤ (maps K U K).card := by
  have hv' : v ∉ (⊥ : Submodule K U) := by simpa using hv
  have hc := outside_penalty (K := K) hv'
  rw [sup_eq_right.mpr bot_le] at hc
  exact hc.trans (card_filter_le _ _)

/-- Fixed good anchor and locked row claims. A pair denotes the two row errors;
a triple gives a direction generator followed by the two errors. -/
theorem anchor_cost
    (parents : Finset (U × U)) (dirs : Finset U) (off : Finset (U × U × U))
    (high : Finset (U →ₗ[K] K)) (failure : Finset ((U →ₗ[K] K) × K))
    (hp : ∀ z ∈ parents, z.1 ≠ 0 ∨ z.2 ≠ 0)
    (hd : ∀ v ∈ dirs, v ≠ 0)
    (ho : ∀ z ∈ off, z.1 ≠ 0 ∧ z.2.2 ∉ Submodule.span K {z.1})
    (cover : ∀ t ∈ failure,
      (∃ z ∈ parents, t ∈ rowTest (⊥ : Submodule K U) z.1 z.2) ∨
      t.1 ∈ high ∨
      (∃ v ∈ dirs, t.1 ∈ ann K (Submodule.span K {v})) ∨
      (∃ z ∈ off, t ∈ rowTest (Submodule.span K {z.1}) z.2.1 z.2.2)) :
    Fintype.card K * failure.card ≤
      (2*parents.card+dirs.card) * Fintype.card K * (maps K U K).card +
      (Fintype.card K)^2 * high.card + 2*off.card*(maps K U K).card := by
  let Q := Fintype.card K
  let P := (maps K U K).card
  let A := parents.biUnion fun z => rowTest (⊥ : Submodule K U) z.1 z.2
  let B := high ×ˢ (univ : Finset K)
  let C := dirs.biUnion fun v => (ann K (Submodule.span K {v})) ×ˢ (univ : Finset K)
  let E := off.biUnion fun z => rowTest (Submodule.span K {z.1}) z.2.1 z.2.2
  have hf : failure ⊆ ((A ∪ B) ∪ C) ∪ E := by
    intro t ht
    rcases cover t ht with h|h|h|h
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_union.mpr (.inl (mem_biUnion.mpr h))))))
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_union.mpr (.inr (mem_product.mpr ⟨h,mem_univ _⟩))))))
    · obtain ⟨v,hv,hk⟩ := h
      exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_biUnion.mpr ⟨v,hv,mem_product.mpr ⟨hk,mem_univ _⟩⟩))))
    · exact mem_union.mpr (.inr (mem_biUnion.mpr h))
  have hA : A.card ≤ parents.card * (2*P) := by
    calc
      _ ≤ ∑ _z ∈ parents, 2*P := by
        apply card_biUnion_le.trans
        refine sum_le_sum fun z hz => ?_
        have h := hp z hz
        have hv : z.1 ∉ (⊥ : Submodule K U) ∨ z.2 ∉ (⊥ : Submodule K U) := by simpa using h
        exact (rowTest_bound hv).trans (Nat.mul_le_mul_left 2 (card_filter_le _ _))
      _ = _ := by simp
  have hB : B.card = high.card * Q := by simp [B,Q]
  have hC : C.card ≤ dirs.card * P := by
    calc
      _ ≤ ∑ _v ∈ dirs, P := by
        apply card_biUnion_le.trans
        refine sum_le_sum fun v hv => ?_
        rw [card_product,card_univ,Nat.mul_comm]
        exact dir_cost (K := K) (hd v hv)
      _ = _ := by simp
  have hE : Q * E.card ≤ off.card * (2*P) := by
    calc
      _ ≤ Q * ∑ z ∈ off, (rowTest (Submodule.span K {z.1}) z.2.1 z.2.2).card :=
        Nat.mul_le_mul_left Q card_biUnion_le
      _ ≤ ∑ _z ∈ off, 2*P := by
        rw [Finset.mul_sum]
        refine sum_le_sum fun z hz => ?_
        obtain ⟨h1,h2⟩ := ho z hz
        refine le_trans (Nat.mul_le_mul_left Q (rowTest_bound (.inr h2))) ?_
        rw [mul_left_comm]
        exact Nat.mul_le_mul_left 2 (dir_cost (K := K) h1)
      _ = _ := by simp
  have htot : failure.card ≤ parents.card * (2*P) + high.card * Q + dirs.card * P + E.card := by
    have h1 := card_le_card hf
    have h2 := card_union_le A B
    have h3 := card_union_le (A ∪ B) C
    have h4 := card_union_le ((A ∪ B) ∪ C) E
    omega
  refine le_trans (Nat.mul_le_mul_left Q htot) ?_
  rw [Nat.mul_add]
  refine le_trans (Nat.add_le_add (le_refl _) hE) ?_
  dsimp [P,Q]
  exact le_of_eq (by ring)
/-- Clearing Q²σq⁴ in the conditional projection bound.
    c = q - (n - T), σ = c / q.  Here P denotes the number of projections.
    The arguments are the preceding probability, record and row-test bounds. -/
theorem projection_budget {q c Q L m P H p M r fail : ℕ}
    (cost : Q*fail ≤ (2*p+r)*Q*P + Q^2*H + 2*M*P)
    (parents : p ≤ L) (directions : r ≤ m)
    (high : c*q^4*H ≤ q*L*P) (off : c*M ≤ q^2*L) :
    c*q^4*Q*fail ≤ ((2*L+m)*c*q^4*Q + L*q*Q^2 + 2*L*q^6) * P := by
  calc
    _ = c*q^4*(Q*fail) := by ring
    _ ≤ c*q^4*((2*p+r)*Q*P + Q^2*H + 2*M*P) := Nat.mul_le_mul_left _ cost
    _ = (2*p+r)*(c*q^4*Q*P) + Q^2*(c*q^4*H) + (2*q^4*P)*(c*M) := by ring
    _ ≤ (2*L+m)*(c*q^4*Q*P) + Q^2*(q*L*P) + (2*q^4*P)*(q^2*L) :=
      Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_left 2 parents) directions))
        (Nat.mul_le_mul_left _ high)) (Nat.mul_le_mul_left _ off)
    _ = _ := by ring

end Anchored

end CST2

#print axioms CST2.exact_lift
#print axioms CST2.weighted
#print axioms CST2.extension
#print axioms CST2.records
#print axioms CST2.parent_cap
#print axioms CST2.anchor_cost
#print axioms CST2.projection_budget

