import V16RankOutput
import V16TailWords

/-! A second interface uses the 126 raw words per row. The bound is on
the joint event of completion and code failure. There is no assumption
that completed samples are uniform conditional on avoiding a timeout. -/
open scoped Classical
noncomputable section
namespace CST2.V16RankComplete
open DualRegister DualJournal V16Parse V16RankTapes ProductAverage
open V16TailWords V16Rank V16Tail
set_option maxHeartbeats 4600000
set_option maxRecDepth 22000
set_option genSizeOf false
set_option genInjectivity false

structure Blocks (Ω : Type) [Fintype Ω] where
  first : Ω → Block 32768
  second : Ω → Block 8192
  first_uniform : ∀ A : Block 32768 → Prop, prob (fun w => A (first w)) = prob A
  second_uniform : ∀ A : Block 8192 → Prop, prob (fun w => A (second w)) = prob A

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

def fromProduct {U : Type} [Fintype U] [Nonempty U]
    (e : Ω ≃ Block 32768 × Block 8192 × U) : Blocks Ω where
  first w := (e w).1
  second w := (e w).2.1
  first_uniform := marginal e
  second_uniform := marginal (e.trans ((Equiv.prodAssoc _ _ _).symm.trans
    ((Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl U)).trans
      (Equiv.prodAssoc _ _ _))))

variable {Spec F K : Type} [Field F] [Field K] [Fintype F] [Fintype K]
  [Algebra F K] {p t : ℕ} [CharP F p] {c : Config Spec F K p}
  (j : Ω → Journal Spec) (x : Ω → Input c t)
  (e : Fin p × Fin p ≃ F) (s : Blocks Ω)

def Fits (e : Fin p × Fin p ≃ F) (s : Blocks Ω) (x : Ω → Input c t) (w : Ω) : Prop :=
  ∃ a : First F, ∃ b : Second F,
    complete c.prime (show 15 ≤ 32 by decide) e (s.first w) a ∧
    complete c.prime (show 13 ≤ 32 by decide) e (s.second w) b ∧
    (x w).d₁ = lift K (bits 11) (matrix 2048 (points F p 2 32768) a) ∧
    (x w).d₂ = lift K (bits 8) (matrix 256 (points F p 8 8192) b)

theorem bounded {bad : Ω → Prop}
    (h : ∀ w, bad w → Fits e s x w ∧ (output (j w) (x w)).code) :
    prob bad ≤ 1/2^255 := by
  have h₁ := V16TailWords.scalar c.prime (show 15 ≤ 32 by decide) e
    (points F p 2 32768) (injective c.prime rfl) 2048 19 2283
  have h₂ := V16TailWords.scalar c.prime (show 13 ≤ 32 by decide) e
    (points F p 8 8192) (injective c.prime rfl) 256 15 293
  rw [c.size] at h₁ h₂
  obtain ⟨r₁,r₂⟩ := V16Zero.sharp c.prime
  refine (combine ((s.first_uniform _).trans_le (h₁.trans r₁))
    ((s.second_uniform _).trans_le (h₂.trans r₂)) ?_).trans (by decide +kernel)
  intro w hw
  obtain ⟨⟨a,b,ha,hb,da,db⟩,code⟩ := h w hw
  have no := V16Parse.code (j w) (x w) code
  rw [da,db] at no
  by_cases z : CodeRank.scalarZeros (matrix 2048 (points F p 2 32768) a) 2283
  · exact Or.inr ⟨b,hb,fun y => no ⟨lift_dist K (bits 11) _ z,lift_dist K (bits 8) _ y⟩⟩
  · exact Or.inl ⟨a,ha,z⟩

theorem sharp :
    prob (fun w => Fits e s x w ∧ (output (j w) (x w)).code) ≤ 1/2^255 :=
  bounded j x e s (fun _ => id)

/-- An empty docket posts no code failure. A parser that aborts by
returning the empty list therefore pays no additional setup charge. -/
theorem certified (h : ∀ w, (x w).entries ≠ [] → Fits e s x w) :
    prob (fun w => (output (j w) (x w)).code) ≤ 14/2^160 := by
  refine (bounded j x e s ?_).trans (by decide +kernel)
  intro w hw
  exact ⟨h w ((code_iff (j w) (x w)).mp hw).1,hw⟩

end CST2.V16RankComplete
