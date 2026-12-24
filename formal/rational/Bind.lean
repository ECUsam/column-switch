import Anchor
import Chart
import RecordGeometry

/-!
The last sentence of Corollary 4.3 on a fixed table. Two independently
batched openings may have different declarations, projected messages,
projections and samples. They must use the same anchor seed and scalar.
Binding a root to this fixed table is a separate part of Appendix B.
-/
open Finset
open scoped Classical
noncomputable section
namespace CST2.Bind
open CST2.Tensor CST2.Coordinates CST2.RecordGeometry

variable {F K N : Type} [Field F] [Field K] [Algebra F K] {a b : ℕ}

abbrev MatrixMap (F : Type) [Field F] (a b : ℕ) :=
  (Word Bool b → F) →ₗ[F] (Word Bool a → F)

abbrev Claim (F K : Type) [Field F] [Field K] [Algebra F K] (a b : ℕ) :=
  Lift.Query (chart F K (Word Bool a)) (Word Bool b → F)

/-- The scalar key is the same contraction as the verifier's anchor query. -/
theorem key_eval (z : Word K a × Word K b) (X : MatrixMap F a b)
    (val : Word Bool a → K) :
    Anchor.key z (embed K X) =
      ∑ i, chi a z.1 i * (query F (chi b z.2) val).eval X i := by
  simp only [Anchor.key, parent, value, query_eval_apply, embed, chart_emb]

variable [Fintype F] [Fintype N]
  {D : N → Word Bool b → F} {Y : N → Word Bool a → F} {T : ℕ}
  {X X' : MatrixMap F a b} {z : Word K a × Word K b}
  {val val' : Word Bool a → K} {v : K}

/-- Two claims of the same commitment scalar have a common parent whenever
the seed separates the frozen table's parents. -/
theorem unique_parent
    (hs : Set.InjOn (Anchor.key z) ↑((parentsAt F D Y T).image (embed K)))
    (hx : T ≤ (supp D Y X).card) (hx' : T ≤ (supp D Y X').card)
    (he : (query F (chi b z.2) val).eval X = val)
    (he' : (query F (chi b z.2) val').eval X' = val')
    (hv : ∑ i, chi a z.1 i * val i = v)
    (hv' : ∑ i, chi a z.1 i * val' i = v) :
    X = X' := by
  have hxmem : embed K X ∈ (parentsAt F D Y T).image (embed K) :=
    mem_image.mpr ⟨X,mem_filter.mpr ⟨mem_maps X,hx⟩,rfl⟩
  have hxmem' : embed K X' ∈ (parentsAt F D Y T).image (embed K) :=
    mem_image.mpr ⟨X',mem_filter.mpr ⟨mem_maps X',hx'⟩,rfl⟩
  apply embed_injective K
  apply hs hxmem hxmem'
  rw [key_eval z X val, key_eval z X' val', he, he', hv, hv']

variable {C C' : Type} {q₀ q₀' : Claim F K a b}
  {q : C → Claim F K a b} {q' : C' → Claim F K a b}

/-- The two sets of queries and response vectors need not be identical.
The designated queries use the same weights computed from the anchor. -/
theorem unique_matches
    (hs : Set.InjOn (Anchor.key z) ↑((parentsAt F D Y T).image (embed K)))
    (hx : T ≤ (supp D Y X).card) (hx' : T ≤ (supp D Y X').card)
    (hm : Lift.Matches q₀ q X) (hm' : Lift.Matches q₀' q' X')
    (star : C) (star' : C')
    (hq : q star = query F (chi b z.2) val)
    (hq' : q' star' = query F (chi b z.2) val')
    (hv : ∑ i, chi a z.1 i * val i = v)
    (hv' : ∑ i, chi a z.1 i * val' i = v) :
    X = X' := by
  have he := hm.2 star
  have he' := hm'.2 star'
  rw [hq, query_value] at he
  rw [hq', query_value] at he'
  exact unique_parent hs hx hx' he he' hv hv'

/-- A witness carries both the exact support and every row equality. -/
def Witness (D : N → Word Bool b → F) (Y : N → Word Bool a → F)
    (q₀ : Claim F K a b) (q : C → Claim F K a b)
    (p : (Word Bool a → K) →ₗ[K] K)
    (x : (Word Bool b → F) →ₗ[F] K) (X : MatrixMap F a b) : Prop :=
  supp D Y X = supp D ((chart F K (Word Bool a)).res p ∘ Y) x ∧
    x = ((chart F K (Word Bool a)).res p).comp X ∧ Lift.Matches q₀ q X

variable [Fintype C] [Fintype C']
  {p p' : (Word Bool a → K) →ₗ[K] K}
  {x x' : (Word Bool b → F) →ₗ[F] K}
  {r : C → K} {r' : C' → K}

/-- Cross-opening uniqueness conditional on both draws lying outside
the failure event counted in the projection bound. -/
theorem bind_two
    (hs : Set.InjOn (Anchor.key z) ↑((parentsAt F D Y T).image (embed K)))
    (star : C) (star' : C')
    (hq : q star = query F (chi b z.2) val)
    (hq' : q' star' = query F (chi b z.2) val')
    (hv : ∑ i, chi a z.1 i * val i = v)
    (hv' : ∑ i, chi a z.1 i * val' i = v)
    (ht : T ≤ (supp D ((chart F K (Word Bool a)).res p ∘ Y) x).card)
    (ht' : T ≤ (supp D ((chart F K (Word Bool a)).res p' ∘ Y) x').card)
    (hp : Lift.Passed q₀ q p r x) (hp' : Lift.Passed q₀' q' p' r' x')
    (ok : ¬ Lift.Failure D Y T q₀ q p r) (ok' : ¬ Lift.Failure D Y T q₀' q' p' r') :
    ∃! X, Witness D Y q₀ q p x X ∧ Witness D Y q₀' q' p' x' X := by
  have h : ∃ X, Witness D Y q₀ q p x X := by
    by_contra hno
    exact ok ⟨x,ht,hp,hno⟩
  have h' : ∃ X', Witness D Y q₀' q' p' x' X' := by
    by_contra hno
    exact ok' ⟨x',ht',hp',hno⟩
  obtain ⟨X,hX⟩ := h
  obtain ⟨X',hX'⟩ := h'
  have join : ∀ Z, Witness D Y q₀ q p x Z → Z = X' := by
    intro Z hZ
    have hz : T ≤ (supp D Y Z).card := by rw [hZ.1]; exact ht
    have hx' : T ≤ (supp D Y X').card := by rw [hX'.1]; exact ht'
    exact unique_matches hs hz hx' hZ.2.2 hX'.2.2 star star' hq hq' hv hv'
  refine ⟨X',⟨(join X hX) ▸ hX,hX'⟩,?_⟩
  exact fun Z hZ => join Z hZ.1

end CST2.Bind

#print axioms CST2.Bind.key_eval
#print axioms CST2.Bind.unique_parent
#print axioms CST2.Bind.unique_matches
#print axioms CST2.Bind.bind_two
