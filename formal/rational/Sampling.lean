import Nominal
import Chart

/-!
Sampling the coordinate vector π is exactly equivalent to taking a uniformly
chosen linear functional, even for a failure event depending on the sample.
The sample space below includes every π and every tuple of batching coefficients.
-/
open Module Finset
open scoped Classical
noncomputable section
namespace CST2.Coordinates

variable {F K B I C N : Type} [Field F] [Field K] [Algebra F K]
  [Fintype K] [Fintype B] [Fintype C] [Fintype N]
  {D : N → I → F} {T L : ℕ}

def sampleFailures (D : N → I → F) (Y : N → B → F) (T : ℕ)
    (q₀ : Lift.Query (chart F K B) (I → F))
    (q : C → Lift.Query (chart F K B) (I → F)) :
    Finset ((B → K) × (C → K)) :=
  univ.filter fun z => Lift.Failure D Y T q₀ q (observer K K B z.1) z.2

/-- Change variables on the full bad event, without choosing or enumerating a candidate. -/
theorem sample_failures_card (D : N → I → F) (Y : N → B → F) (T : ℕ)
    (q₀ : Lift.Query (chart F K B) (I → F))
    (q : C → Lift.Query (chart F K B) (I → F)) :
    (sampleFailures D Y T q₀ q).card = (Lift.failures D Y T q₀ q).card := by
  let e := Equiv.prodCongr (observer K K B) (Equiv.refl (C → K))
  apply Finset.card_bij (fun x _ => e x)
  · intro x hx
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_maps _, mem_univ _⟩, (mem_filter.mp hx).2⟩
  · intro x _ y _ he
    exact e.injective he
  · intro y hy
    obtain ⟨x,rfl⟩ := e.surjective y
    exact ⟨x, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩, rfl⟩

variable [Fintype F] [Fintype I]

/-- Corollary 4.3 over uniform independent vectors in the extension field.
The fixed term q₀ may be the empty query. The anchor lies among the
independently sampled coefficients indexed by C. -/
theorem sample_bound {n : ℕ}
    (hL : ListBound F D T L) (hq : L < Fintype.card F)
    (hsize : Fintype.card N ≤ n) (hn : n - T < Fintype.card F)
    (hk : Fintype.card K = Fintype.card F ^ 3)
    (Y : N → B → F) (m : ℕ)
    (q₀ : Lift.Query (chart F K B) (I → F))
    (q : C → Lift.Query (chart F K B) (I → F)) (star : C)
    (hg : Lift.Good (chart F K B) D Y T m (q star)) :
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
  exact Lift.nominal_projection hL hq hsize hn hk Y m q₀ q star hg

end CST2.Coordinates
#print axioms CST2.Coordinates.sample_failures_card
#print axioms CST2.Coordinates.sample_bound
