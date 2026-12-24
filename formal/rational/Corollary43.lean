import Lemma42
import Sampling
import Bind

/-! Anchored projection for a frozen table with arbitrary visible columns.
Uniform π and the actual independent batching coefficients are sampled.
The separately fixed term can be empty. -/
open Finset Module
open scoped Classical
noncomputable section
namespace CST2.Head
open Tensor Lift Coordinates RecordGeometry CST2.Bind
set_option maxHeartbeats 1200000

variable {F K N C C' : Type} [Field F] [Field K] [Algebra F K]
  [Fintype F] [Fintype N] {a b n m T L : ℕ}
  {D : N → Word Bool b → F} {Y : N → Word Bool a → F}
  {z : Word K a × Word K b} {val : Word Bool a → K}

/-- The geometric event holds before any particular response is selected. -/
theorem Valid.good (hz : Valid K D Y T m z) (val : Word Bool a → K) :
    Good (chart F K (Word Bool a)) D Y T m (query F (chi b z.2) val) := by
  intro y
  have h := (hz.2 y).le
  simp only [onLine, query_eval, Geometry.line, embed] at h ⊢
  exact h

variable [Fintype K] [Fintype C]

/-- Corollary 4.3, probability part. Clearing c q⁴ Q² preserves all
terms including the exact floor in J and the rank-one off-line term. -/
theorem corollary43 (hL : ListBound F D T L) (hq : L < Fintype.card F)
    (hN : Fintype.card N ≤ n) (hn : n - T < Fintype.card F)
    (hk : Fintype.card K = Fintype.card F ^ 3)
    (hz : Valid K D Y T m z)
    (q₀ : Claim F K a b) (q : C → Claim F K a b) (star : C)
    (ha : q star = query F (chi b z.2) val) :
    let qf := Fintype.card F
    let c := qf - (n - T)
    let J := (qf * L) / c
    let Q := Fintype.card K
    c*qf^4*Q*(Q*(sampleFailures D Y T q₀ q).card) ≤
      ((2*J+m)*c*qf^4*Q + L*qf*Q^2 + 2*L*qf^6) *
        Fintype.card ((Word Bool a → K) × (C → K)) := by
  apply sample_bound hL hq hN hn hk Y m q₀ q star
  rw [ha]
  exact hz.good val

abbrev Draw (K C : Type) (a : ℕ) := (Word Bool a → K) × (C → K)
abbrev obs (w : Draw K C a) := observer K K (Word Bool a) w.1

omit [Fintype F] in
/-- Direct interpretation of the finite event as simultaneous lifting
of all projected messages, including messages chosen after the draw. -/
theorem lift_all {q₀ : Claim F K a b} {q : C → Claim F K a b}
    {w : Draw K C a} (ok : w ∉ sampleFailures D Y T q₀ q)
    (x : (Word Bool b → F) →ₗ[F] K)
    (ht : T ≤ (supp D (observer F K (Word Bool a) w.1 ∘ Y) x).card)
    (hp : Passed q₀ q (obs w) w.2 x) :
    ∃ X, Witness D Y q₀ q (obs w) x X := by
  by_contra h
  apply ok
  refine mem_filter.mpr ⟨mem_univ _, x, ?_, hp, h⟩
  rw [chart_res]
  exact ht

/-- Corollary 4.3, uniqueness part. Both projections and even the
batching index types may differ. Only the frozen table, seed and v agree. -/
theorem unique_openings [Fintype C']
    {q₀ q₀' : Claim F K a b} {q : C → Claim F K a b} {q' : C' → Claim F K a b}
    {val' : Word Bool a → K} {v : K}
    {w : Draw K C a} {w' : Draw K C' a} {x x' : (Word Bool b → F) →ₗ[F] K}
    (hz : Valid K D Y T m z)
    (star : C) (star' : C')
    (ha : q star = query F (chi b z.2) val)
    (ha' : q' star' = query F (chi b z.2) val')
    (hv : ∑ i, chi a z.1 i * val i = v)
    (hv' : ∑ i, chi a z.1 i * val' i = v)
    (ht : T ≤ (supp D (observer F K (Word Bool a) w.1 ∘ Y) x).card)
    (ht' : T ≤ (supp D (observer F K (Word Bool a) w'.1 ∘ Y) x').card)
    (hp : Passed q₀ q (obs w) w.2 x) (hp' : Passed q₀' q' (obs w') w'.2 x')
    (ok : w ∉ sampleFailures D Y T q₀ q)
    (ok' : w' ∉ sampleFailures D Y T q₀' q') :
    ∃! X, Witness D Y q₀ q (obs w) x X ∧ Witness D Y q₀' q' (obs w') x' X := by
  refine bind_two hz.1 star star' ha ha' hv hv' ?_ ?_ hp hp' ?_ ?_
  · unfold obs
    rw [chart_res]
    exact ht
  · unfold obs
    rw [chart_res]
    exact ht'
  · exact fun h => ok (mem_filter.mpr ⟨mem_univ _, h⟩)
  · exact fun h => ok' (mem_filter.mpr ⟨mem_univ _, h⟩)

end CST2.Head
#print axioms CST2.Head.Valid.good
#print axioms CST2.Head.corollary43
#print axioms CST2.Head.lift_all
#print axioms CST2.Head.unique_openings
