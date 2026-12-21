import RankFilter
import Sharpen

/-!
Appendix A.1. Fix a finite index type P for the selected exceptional
points. Their challenge coordinates are pairwise distinct. The two
dimensions below are literally the ranks of (1,r,y) and (v,rv).
The proof also applies if an endpoint happens to satisfy the hypotheses.
-/
open Module Finset
open scoped Classical
noncomputable section
namespace CST2.TwoRanks
open Growth RowSpan Retain RankFilter
set_option maxHeartbeats 900000

variable {E P I V U : Type} [Field E] [AddCommGroup V] [Module E V]
  [AddCommGroup U] [Module E U] [Fintype I] [Fintype P]
  {r : P → E} {y : P → V} {D : I → V →ₗ[E] U}
  {F₀ F₁ : I → U} {present : Finset I} {Z T : ℕ}

def d (r : P → E) (y : P → V) :=
  finrank E (Submodule.span E (Set.range (point r y)))

def j (r : P → E) (y : P → V) :=
  finrank E (Submodule.span E (Set.range (doubled r (point r y))))

/-- The second filter stops at growth zero with at most d points,
or at a set of at most n+d points while growth is positive. -/
theorem by_growth (hr : Function.Injective r) (hZT : Z < T)
    (hT : T ≤ Fintype.card I) (hm : Near r y D F₀ F₁ present T)
    (hn : ∀ x, Affine.NoLift r y D F₀ F₁ present x) (hdist : Dist D Z) :
    let w := space r y
    let c := rate (Fintype.card I) Z T
    (Fintype.card P : ℚ) ≤ max ((Fintype.card I : ℚ) + finrank E w) (c*finrank E w) *
      c ^ (finrank E (aug r w) - finrank E w - 1) := by
  have h := sharp (Affine.hit r y D F₀ F₁ present) hZT hT hm univ
    (gap r (space r y)) (finrank E (space r y))
    (fun _ _ hzero => Core.zero_gap hr hzero (one_mem r y))
    (fun u _ hbig hp => high_growth hr hn hdist u hbig hp)
  simp only [card_univ, gap, rk_univ] at h
  exact h

variable [FiniteDimensional E V]

/-- Simultaneous ordinary and improved augmented bounds. -/
theorem sharpened (hr : Function.Injective r) (hZT : Z < T)
    (hT : T ≤ Fintype.card I) (hm : Near r y D F₀ F₁ present T)
    (hn : ∀ x, Affine.NoLift r y D F₀ F₁ present x) (hdist : Dist D Z) :
    let n := Fintype.card I
    let c := rate n Z T
    (Fintype.card P : ℚ) ≤ n * c ^ (d r y - 2) ∧
    (Fintype.card P : ℚ) ≤ max ((n : ℚ) + d r y) (c*d r y) *
      c ^ (j r y - d r y - 1) := by
  have h₁ := ordinary hr hZT hT hm hn hdist
  have h₂ := by_growth hr hZT hT hm hn hdist
  have hd : finrank E (space r y) = d r y := dim_rows E (point r y)
  have hj : finrank E (aug r (space r y)) = j r y := by
    rw [space, aug_rows]
    exact dim_rows E (doubled r (point r y))
  intro n c
  rw [← hd, ← hj]
  exact ⟨h₁,h₂⟩

/-- Lemma A.1 with both printed factors and the truncated exponents.
No pencil-rank, root-count, incidence or filtering postulate is used. -/
theorem lemmaA1 (hr : Function.Injective r) (hP : 2 ≤ Fintype.card P) (hZT : Z < T)
    (hT : T ≤ Fintype.card I) (hm : Near r y D F₀ F₁ present T)
    (hn : ∀ x, Affine.NoLift r y D F₀ F₁ present x) (hdist : Dist D Z) :
    let n := Fintype.card I
    let c := ((n : ℚ) - Z)/(T - Z : ℚ)
    (Fintype.card P : ℚ) ≤ n * c ^ (d r y - 2) ∧
    (Fintype.card P : ℚ) ≤ ((n : ℚ)+1)*d r y * c ^ (j r y - d r y - 1) := by
  have hd : 0 < d r y := by
    have h := dim_two hr y hP
    rw [space, dim_rows] at h
    exact lt_of_lt_of_le (by decide : 0 < 2) h
  have h := sharpened hr hZT hT hm hn hdist
  exact ⟨h.1,h.2.trans (weaken hZT hT hd)⟩

end CST2.TwoRanks
#print axioms CST2.TwoRanks.by_growth
#print axioms CST2.TwoRanks.sharpened
#print axioms CST2.TwoRanks.lemmaA1
