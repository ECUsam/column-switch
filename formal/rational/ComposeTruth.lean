import ComposeAlgebra
import ComposeGated
import Mathlib.Tactic.ByContra

/-!
Semantic adapters for the log. They give the support and arithmetic
identities at every tested opening of an address. In particular the sampled
error coefficients are fixed by the residual coins and indices, before any
weights. No event containment or fee is needed for these three read types.
-/
open Finset Polynomial
noncomputable section
namespace RationalSwitch.Compose
open Numeric ColumnSwitch

variable {I O C X M Y Z F K : Type} [Field F] [Fintype K]
  {r : Y → Trace I O C X M} {i : I} {l c : Bool}

theorem testedFault {s : Stage} (one : fixed r i s) {a : Y} (he : (r a).fault i) :
    ∃ o, (r a).key o s = i ∧ (r a).tested o s ∧ (r a).failure o s := by
  obtain ⟨o, d, hd, ht, hf⟩ := he
  have eq := one a o d hd ht
  subst d
  exact ⟨o, hd, ht, hf⟩

structure TailFacts (p : Trace I O C X M) (o : O)
    (a : Indices (points c) (tailDraws c)) (S : Finset (Fin (points c))) : Prop where
  threshold : p.A = tailMax c + 1
  support : p.jointSupport o = S.image Fin.val
  hits : p.tailHits o ↔ ∀ j, a j ∈ S

theorem TailFacts.hit (one : fixed r i .tail)
    (view : Y ≃ Z × Indices (points c) (tailDraws c))
    (S : Z → Finset (Fin (points c)))
    (data : ∀ z a o, let p := r (view.symm (z, a))
      p.key o .tail = i → p.tested o .tail → TailFacts p o a (S z)) :
    ∀ z a, (r (view.symm (z, a))).fault i → (S z).card ≤ tailMax c ∧ ∀ j, a j ∈ S z := by
  intro z a he
  obtain ⟨o, ho, ht, hf⟩ := testedFault one he
  have d := data z a o ho ht
  obtain ⟨hits, small⟩ := hf
  rw [d.threshold, d.support, card_image_of_injective _ Fin.val_injective] at small
  exact ⟨Nat.le_of_lt_succ small, d.hits.mp hits⟩

structure HeadFacts (p : Trace I O C X M) (o : O)
    (a : Indices (headLen l) (headDraws l)) (S : Finset (Fin (headLen l)))
    (e : F) (u v : Weights F (headDraws l)) : Prop where
  threshold : p.T = headMax l + 1
  support : p.exactHead o = S.image Fin.val
  hits : p.headHits o ↔ ∀ j, a j ∈ S
  coeff : ∀ j, a j ∈ S ↔ u j = 0
  target : p.target o ↔ e = 0
  equation : p.sampledEquation o ↔ e + (∑ j, v j * u j) = 0

theorem HeadFacts.hit (one : fixed r i .head)
    (view : Y ≃ Z × Indices (headLen l) (headDraws l) × Weights F (headDraws l))
    (S : Z → Finset (Fin (headLen l))) (e : Z → Indices (headLen l) (headDraws l) → F)
    (u : Z → Indices (headLen l) (headDraws l) → Weights F (headDraws l))
    (data : ∀ z a v o, let p := r (view.symm (z, a, v))
      p.key o .head = i → p.tested o .head → HeadFacts p o a (S z) (e z a) (u z a) v) :
    ∀ z a v, (r (view.symm (z, a, v))).fault i →
      ((S z).card ≤ headMax l ∧ ∀ j, a j ∈ S z) ∨ cancels (e z a) (u z a) v := by
  intro z a v he
  obtain ⟨o, ho, ht, hf⟩ := testedFault one he
  have d := data z a v o ho ht
  obtain ⟨eq, neg | ⟨hits, small⟩⟩ := hf
  · right
    refine ⟨?_, d.equation.mp eq⟩
    by_contra! h
    exact neg ⟨d.target.mpr h.1, d.hits.mpr fun j => (d.coeff j).mpr (h.2 j)⟩
  · rw [d.threshold, d.support, card_image_of_injective _ Fin.val_injective] at small
    exact .inl ⟨Nat.le_of_lt_succ small, d.hits.mp hits⟩

def child (p : Trace I O C X M) (o : O) : Stage → Prop
  | .first j => p.firstClaim o (j.val + 1)
  | .last j => p.lastClaim o (j.val + 1)
  | _ => False

def parent (p : Trace I O C X M) (o : O) : Stage → Prop
  | .first j => p.firstClaim o j.val
  | .last j => p.lastClaim o j.val
  | _ => False

structure RoundFacts (p : Trace I O C X M) (o : O) (stage : Stage)
    (d : RoundData F K) (x : F) : Prop where
  before : parent p o stage ↔ d.parent = dot d.w₀ d.x₀ + dot d.w₁ d.x₁
  after : child p o stage ↔
    (reply d.parent d.a d.b).eval x = dot (line d.w₀ d.w₁ x) (line d.x₀ d.x₁ x)

theorem RoundFacts.hit (stage : Stage)
    (round : (∃ j, stage = .first j) ∨ (∃ j, stage = .last j)) (one : fixed r i stage)
    (view : Y ≃ Z × F) (data : Z → RoundData F K)
    (facts : ∀ z x o, let p := r (view.symm (z, x))
      p.key o stage = i → p.tested o stage → RoundFacts p o stage (data z) x) :
    ∀ z x, (r (view.symm (z, x))).fault i → (data z).collision x := by
  intro z x he
  obtain ⟨o, ho, ht, hf⟩ := testedFault one he
  have d := facts z x o ho ht
  have fail : child (r (view.symm (z, x))) o stage ∧ ¬ parent (r (view.symm (z, x))) o stage := by
    rcases round with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> exact hf
  exact ⟨fun eq => fail.2 (d.before.mpr eq), d.after.mp fail.1⟩

end RationalSwitch.Compose

