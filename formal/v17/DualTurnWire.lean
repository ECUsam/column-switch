import BatchWire
import PathEvents

/-! Hybrid, Appendix D.3. Fixed draw order, the 34-coordinate tape and
the three-fold switch. The first 27 occurrences reuse seed coordinates
and the next occurrence carries the linear power. No deduplication. -/
open Finset Polynomial
open scoped Classical
noncomputable section
namespace CST2.DualTurn
open ReverseBatch ReverseFold ReverseThree HonestRun DrawLaw BatchLaw
set_option maxHeartbeats 3800000
set_option maxRecDepth 9000

/-- Positions 0..26, 27, and 28..27+i. -/
def slots (i : ℕ) : (Fin 27 ⊕ Unit ⊕ Fin i) ≃ Fin (28+i) where
  toFun
    | .inl t => ⟨t.val, by omega⟩
    | .inr (.inl _) => ⟨27, by omega⟩
    | .inr (.inr t) => ⟨28+t.val, by omega⟩
  invFun t := if h : t.val < 27 then .inl ⟨t.val,h⟩
    else if u : t.val = 27 then .inr (.inl ()) else .inr (.inr ⟨t.val-28, by omega⟩)
  left_inv := by
    rintro (t | _ | t)
    · simp [t.isLt]
    · simp
    · have h₁ : ¬ 28+t.val < 27 := by omega
      have h₂ : 28+t.val ≠ 27 := by omega
      simp [h₁,h₂]
  right_inv := by
    intro t
    dsimp only
    split_ifs with h u
    · rfl
    · exact Fin.ext u.symm
    · apply Fin.ext
      dsimp only
      omega

def shifts {E : Type} (z : Fin 34 → E) (j : Fin 27) := z ⟨j.val, by omega⟩

/-- Two adjacent blocks inherit the scalar injectivity threshold. -/
theorem inherit_dist {E V U W B : Type} [Field E] [AddCommGroup V] [Module E V]
    [AddCommGroup W] [Module E W] [AddCommGroup U] [Module E U]
    [AddCommGroup B] [Module E B] {n d : ℕ}
    {f : Step E (Fin n) V U} {g : Step E (Fin n) W B}
    (l : Link f g) (hd : RankFilter.Dist g.D d) : RankFilter.Dist f.D d := by
  intro S hS x y he
  obtain ⟨x,rfl⟩ := l.join.surjective x
  obtain ⟨y,rfl⟩ := l.join.surjective y
  have paired : ∀ i ∈ S, g.D i x.1 = g.D i y.1 ∧ g.D i x.2 = g.D i y.2 := by
    intro i hi
    have hh := he i hi
    rw [l.code,l.code] at hh
    exact Prod.mk.inj (l.pack.injective hh)
  exact congrArg l.join (Prod.ext (hd _ hS _ _ fun i hi => (paired i hi).1)
    (hd _ hS _ _ fun i hi => (paired i hi).2))

variable {E Y : Type} [Field E] {N : ℕ}

/-- A switch stores the raw old-state linear forms and the next table.
The first two folded columns have sizes four and two. The initial
endpoint equality is checked by the verifier rather than stored here. -/
structure Block (a : State E Y N) (n i k m : ℕ) where
  seed : Fin 34 → E
  draw : Fin (28+i) → Fin N
  scalar : E
  extra : Fin i → E
  announced : E
  f : Step E (Fin n) (Vec E (k+2)) ((E × E) × (E × E))
  g : Step E (Fin n) (Vec E (k+1)) (E × E)
  j : Step E (Fin n) (Vec E k) E
  fg : Link f g
  gj : Link g j
  flat : (Vec E (k+2) × Vec E (k+2)) ≃ Y
  directions : (Fin m → E) ≃ₗ[E] ReplyModel.Pair E (Vec E (k+2))
  direction : (f.h,f.k) = directions (Eliminate.H m seed)
  left : Vec E (k+2) →ₗ[E] E
  right : Vec E (k+2) →ₗ[E] E
  A : Fin N → Vec E (k+2) →ₗ[E] E
  B : Fin N → Vec E (k+2) →ₗ[E] E
  ν : E
  leaf : Fin N → E
  delta : ∀ x, a.delta (flat x) = left x.1 + right x.2 - ν
  residual : ∀ x t, a.residual (flat x) t = A t x.1 + B t x.2 - leaf t
  weightA : f.a = BatchWire.bump left A draw (BatchWire.weight (slots i) (shifts seed) (scalar,extra))
  weightB : f.b = BatchWire.bump right B draw (BatchWire.weight (slots i) (shifts seed) (scalar,extra))

end CST2.DualTurn
