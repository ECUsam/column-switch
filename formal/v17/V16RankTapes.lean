import V16Rank
import V16TailRow
import DrawLaw
import Mathlib.Logic.Equiv.Fin.Basic

/-! The indexed tail matrices on a finite execution space. The order of
the coefficients puts the first Boolean coordinate in the high bit.
Each complete table has its product law. The two tables need not be
independent of one another or of the parsed messages. -/
open scoped Classical
noncomputable section
namespace CST2.V16RankTapes
open Tensor HonestRun ProductAverage V16Tail V16Rank
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000

def bits : (b : ℕ) → Fin (2^b) ≃ Word Bool b
  | 0 => finOneEquiv
  | b+1 => (finCongr (pow_succ' 2 b)).trans
      (finProdFinEquiv.symm.trans (Equiv.prodCongr finTwoEquiv (bits b)))

theorem high (b : ℕ) (a : Bool) (u : Word Bool b) :
    ((bits (b+1)).symm (a,u)).val =
      ((bits b).symm u).val + 2^b * (finTwoEquiv.symm a).val := by
  rfl

abbrev First (F : Type) := Tape F 32768 19
abbrev Second (F : Type) := Tape F 8192 15

structure Setup (Ω F : Type) [Fintype Ω] [Fintype F] where
  first : Ω → First F
  second : Ω → Second F
  first_uniform : ∀ A : First F → Prop, prob (fun w => A (first w)) = prob A
  second_uniform : ∀ A : Second F → Prop, prob (fun w => A (second w)) = prob A

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

theorem marginal {T U : Type} [Fintype T] [Fintype U] [Nonempty U]
    (e : Ω ≃ T × U) (A : T → Prop) :
    prob (fun w => A (e w).1) = prob A := by
  let x := Classical.arbitrary Ω
  rw [StreamUnion.prob_eq _ x]
  apply Eq.trans (DrawLaw.suffix ⊤ _ x e e.symm e.right_inv
    (fun w => ⟨fun _ => e.symm_apply_apply w, fun _ => trivial⟩))
  simp only [Equiv.apply_symm_apply]
  exact DrawLaw.marginal (Y:=U) A

variable {F : Type} [Field F] [Fintype F] (K : Type) [Field K] [Algebra F K]
  (p : ℕ)

def fromProduct {U : Type} [Fintype U] [Nonempty U]
    (e : Ω ≃ First F × Second F × U) : Setup Ω F where
  first w := (e w).1
  second w := (e w).2.1
  first_uniform := marginal e
  second_uniform := marginal (e.trans ((Equiv.prodAssoc _ _ _).symm.trans
    ((Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl U)).trans
      (Equiv.prodAssoc _ _ _))))

def row₁ (s : Setup Ω F) (w : Ω) : Fin 32768 → Vec K 11 →ₗ[K] K :=
  lift K (bits 11) (matrix 2048 (points F p 2 32768) (s.first w))

def row₂ (s : Setup Ω F) (w : Ω) : Fin 8192 → Vec K 8 →ₗ[K] K :=
  lift K (bits 8) (matrix 256 (points F p 8 8192) (s.second w))

variable [Fintype K]

def Good (s : Setup Ω F) (w : Ω) : Prop :=
  RankFilter.Dist (row₁ K p s w) 2283 ∧ RankFilter.Dist (row₂ K p s w) 293

theorem bound (s : Setup Ω F) {a b : ℚ}
    (h₁ : prob (fun z : First F =>
      ¬ CodeRank.scalarZeros (matrix 2048 (points F p 2 32768) z) 2283) ≤ a)
    (h₂ : prob (fun z : Second F =>
      ¬ CodeRank.scalarZeros (matrix 256 (points F p 8 8192) z) 293) ≤ b)
    {bad : Ω → Prop} (hb : ∀ w, bad w → ¬ Good K p s w) :
    prob bad ≤ a+b := by
  refine combine ((s.first_uniform _).trans_le h₁) ((s.second_uniform _).trans_le h₂) ?_
  intro w hw
  by_cases h : CodeRank.scalarZeros (matrix 2048 (points F p 2 32768) (s.first w)) 2283
  · exact Or.inr fun g => hb w hw ⟨lift_dist K (bits 11) _ h,lift_dist K (bits 8) _ g⟩
  · exact Or.inl h

end CST2.V16RankTapes
