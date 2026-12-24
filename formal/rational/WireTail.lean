import GoodSelection
import ComposeAlgebra
import Mathlib.Algebra.Polynomial.Monic

/-! A fixed solution of the simultaneous linear equations for G₁.
The second polynomial and its matching subset can depend on the new point. -/
noncomputable section
open scoped Classical
open Finset Polynomial ColumnSwitch.Tail
namespace RationalSwitch.Wire
open Compose Numeric
set_option maxHeartbeats 1300000

variable {B K : Type} [Field B] [Field K] [Algebra B K] {c : Bool}

structure TailPage (B : Type) (c : Bool) where
  atPoint : Fin (points c) → B
  distinct : Function.Injective atPoint
  U : Fin 96 → Fin (points c) → B
  domain : Finset (Fin (points c))

structure First (B : Type) [Field B] (c : Bool) where
  page : TailPage B c
  coins : Draws B c
  reply : FirstPolynomial B c

def First.S (f : First B c) :=
  firstMatches f.page.atPoint f.page.U f.page.domain f.coins f.reply

def First.rational (f : First B c) :=
  Good.Common (1024 + degree c) (degree c) f.page.atPoint f.page.U f.S

structure Solution (B : Type) [Field B] (c : Bool) where
  D : B[X]
  P : Fin 96 → B[X]
  monic : D.Monic
  den : D.natDegree ≤ degree c
  num : ∀ i, (P i).natDegree < 1024 + degree c

def First.solves (f : First B c) (s : Solution B c) :=
  ∀ i, Good.Fits f.page.atPoint f.S (f.page.U i) s.D (s.P i)

theorem First.exists_solution (f : First B c) (h : f.rational) : ∃ s, f.solves s := by
  obtain ⟨D, hD, hden, rows⟩ := h
  choose P hP fit using rows
  let a := (leadingCoeff D)⁻¹
  have mon : (C a * D).Monic := by
    rw [mul_comm]
    exact monic_mul_leadingCoeff_inv hD
  refine ⟨⟨C a * D, fun j => C a * P j, mon, (natDegree_C_mul_le _ _).trans hden,
    fun j => (natDegree_C_mul_le _ _).trans_lt (hP j)⟩, ?_⟩
  intro j i hi
  simp only [eval_mul, eval_C, mul_assoc, fit j i hi]

def First.solve (f : First B c) : Solution B c :=
  if h : f.rational then (f.exists_solution h).choose
  else ⟨1, fun _ => 0, monic_one, by simp, by simp⟩

theorem First.exact (f : First B c) (h : f.rational) : f.solves f.solve := by
  rw [solve, dite_eq_left h]
  exact (f.exists_solution h).choose_spec

structure BeforeLink (B K : Type) [Field B] [Field K] (c : Bool) where
  first : First B c
  h : K[X]
  low : h.natDegree < 32
  y : Fin 96 → K
  θ : Fin 32 → K

def BeforeLink.readout (b : BeforeLink B K c) : Readout K (Fin 96) (degree c) where
  D := b.first.solve.D.map (algebraMap B K)
  h := b.h
  P i := (b.first.solve.P i).map (algebraMap B K)
  y := b.y
  θ := b.θ
  monic := b.first.solve.monic.map _
  den := natDegree_map_le.trans b.first.solve.den
  num i := natDegree_map_le.trans_lt (b.first.solve.num i)
  low := b.low

def BeforeLink.output (b : BeforeLink B K c) (v : Fin 32) :=
  direct b.readout.D b.readout.P b.y b.θ v.val

def BeforeLink.linked (b : BeforeLink B K c) :=
  (fun v : Fin 32 => b.h.coeff v.val) = b.output

structure Second (B K : Type) [Field B] [Field K] (c : Bool) where
  before : BeforeLink B K c
  ζ : K
  L : Fin 96 → K[X]
  g : K[X]

namespace Second
variable (s : Second B K c)

def point (j : Fin (points c)) := algebraMap B K (s.before.first.page.atPoint j)
def symbol (i : Fin 96) (j : Fin (points c)) := algebraMap B K (s.before.first.page.U i j)

def joint := s.before.first.S.filter fun j =>
  s.g.eval (s.point j) = ∑ i, (s.L i).eval (s.point j ^ 32) * s.symbol i j

def checked :=
  (∀ i, (s.L i).natDegree ≤ 5) ∧ s.g.natDegree < 32 * 32 + 5 * 32 ∧
  (∀ i, (s.L i).eval s.ζ = s.before.y i) ∧
  s.before.h.eval s.ζ = ∑ u, s.before.θ u * (block u s.g).eval s.ζ

theorem subset : s.joint.image Fin.val ⊆ s.before.first.S.image Fin.val :=
  image_mono _ (filter_subset _ _)

theorem separates (hc : s.checked) (hr : s.before.first.rational)
    (hl : 1024 + 3 * degree c ≤ (s.joint.image Fin.val).card)
    (hne : ¬ s.before.linked) :
    s.before.readout.collision (Fin (1024 + 3 * degree c)) s.ζ := by
  rw [card_image_of_injective _ Fin.val_injective] at hl
  have hg : Fintype.card (Fin (1024 + 3 * degree c)) ≤ Fintype.card s.joint := by
    rw [Fintype.card_fin, Fintype.card_coe]
    exact hl
  let e := Function.Embedding.nonempty_of_card_le hg |>.some
  let u := fun i => (e i).val
  have hu : Function.Injective u := Subtype.val_injective.comp e.injective
  have hm : ∀ i, u i ∈ s.joint := fun i => (e i).property
  have hp : Function.Injective s.point :=
    (algebraMap B K).injective.comp s.before.first.page.distinct
  refine ⟨?_, s.L, s.g, s.point ∘ u, fun j => s.symbol j ∘ u,
    hp.comp hu, hc.1, hc.2.1, ?_, ?_, hc.2.2.1, hc.2.2.2⟩
  · by_contra! h
    exact hne (funext fun i => h i.val i.isLt)
  · intro i j
    have hf := s.before.first.exact hr i (u j) (mem_filter.mp (hm j)).1
    simp only [Function.comp_apply, BeforeLink.readout, point, symbol,
      eval_map, eval₂_at_apply, ← map_mul, hf]
  · intro j
    exact (mem_filter.mp (hm j)).2

end Second
end RationalSwitch.Wire
