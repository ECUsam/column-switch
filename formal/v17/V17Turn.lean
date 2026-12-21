import V16SwitchBuild

/-! Registers for a turn. Only the active reply is retained. The seed
register does not carry the announced cubic coefficient or batch data.
A representative of the *previous* history need not predict any draw. -/
open Finset Polynomial
open scoped Classical
noncomputable section
namespace CST2.V17Turn
open DrawLaw BatchLaw DualTurn TapeFees ReplyModel HonestRun FoldStage V16Switch
open WorkNumbers (Stage)
set_option maxHeartbeats 4000000
set_option maxRecDepth 22000
set_option genSizeOf false
set_option genInjectivity false

attribute [local instance 2100] V16Switch.batchFinite

structure Frozen (E : Type) [Field E] [Fintype E] (N n i k m Z : ℕ) (d : Stage) where
  dirs : (Fin m → E) ≃ₗ[E] Pair E (Vec E (k+2))
  parents : Finset (Vec E (k+2) × Vec E (k+2))
  batch : BatchLaw.Data E (Fin 34 → E) (Fin i) N (28+i)
  old : ℕ
  first : Table E (Vec E (k+2)) ((E × E) × (E × E)) (BatchDraw E N i) n Z d.T d.L 34
  second : Table E (Vec E (k+1)) (E × E) (BatchDraw E N i × E) n Z d.T d.L 34
  third : Table E (Vec E k) E (BatchDraw E N i × E × E) n Z d.T d.L 34
  e₂ : (Vec E (k+2) →ₗ[E] E) ≃ₗ[E] Pair E (Vec E (k+1))
  e₃ : (Vec E (k+1) →ₗ[E] E) ≃ₗ[E] Pair E (Vec E k)
  q₁ : BatchDraw E N i → (Fin 34 → E) → E[X]
  q₂ : BatchDraw E N i × E → (Fin 34 → E) → E[X]
  q₃ : BatchDraw E N i × E × E → (Fin 34 → E) → E[X]

variable {E Y : Type} [Field E] [Fintype E] {N n i k m Z : ℕ} {o d : Stage}
    {a : ReverseBatch.State E Y N} {b : Block a n i k m}

abbrev Answer (E : Type) (N i : ℕ) (u : Fin 5) :=
  IssueTurnKeys.alphabet (Fin 34 → E) (BatchDraw E N i) E u

def inspect (z : Frozen E N n i k m Z d) (u : Fin 5) (x : TurnTape E N i)
    (y : Answer E N i u) : Prop :=
  let l := FoldRule.rule true d.k 1 z.first (fun _ => z.dirs.toLinearMap) z.q₁
  let r := FoldRule.rule true d.k 2 z.second (fun t => FoldMaps.second t.2 z.dirs z.e₂) z.q₂
  let s := FoldRule.rule true d.k 3 z.third
    (fun t => FoldMaps.third t.2.1 t.2.2 z.dirs z.e₂ z.e₃) z.q₃
  let A := FoldDraws.events (rates E d) l r s
  let ev := eventAt A (FiveKeys.lock z.dirs z.parents) (BatchLaw.sample z.batch z.old)
    (BatchLaw.cancel z.batch) (FoldDraws.fold (rates E d) l r s) u
  Potential.V (hist _ _ _) A Charges.δ u x < 1 ∧
    possible u x (IssueTurnKeys.read _ _ _ u) ev y

def freeze (h : Sheet b o d Z) (u : Fin 5) : Frozen E N n i k m Z d where
  dirs := b.directions
  parents := b.parents d.T
  batch := if u = 1 then b.dataAt d.T else ⟨fun _ => ∅,0,0,0,0,0⟩
  old := o.T
  first := h.first
  second := h.second
  third := h.third
  e₂ := h.e₂
  e₃ := h.e₃
  q₁ := if u = 2 then h.q₁ else 0
  q₂ := if u = 3 then h.q₂ else 0
  q₃ := if u = 4 then h.q₃ else 0

theorem same (h : Sheet b o d Z) (u : Fin 5) :
    inspect (freeze h u) u b.tape = (fee h u (IssueTurnKeys.position _ _ _ u)).test := by
  fin_cases u <;> rfl

theorem prefix_eq (z : Frozen E N n i k m Z d) (u : Fin 5) (x v : TurnTape E N i)
    (hv : (hist _ _ _ u).r x v) : inspect z u x = inspect z u v := by
  funext y
  dsimp only [inspect]
  rw [Adaptive.adapted _ _ u hv]
  apply propext
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨w,hw,rfl,ew⟩
    exact ⟨w,(hist _ _ _ u).trans' ((hist _ _ _ u).symm' hv) hw,rfl,ew⟩
  · rintro ⟨w,hw,rfl,ew⟩
    exact ⟨w,(hist _ _ _ u).trans' hv hw,rfl,ew⟩

end CST2.V17Turn
