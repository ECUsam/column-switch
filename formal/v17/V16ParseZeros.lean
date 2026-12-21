import V16RankRead

/-! Reflect distance along the scalar embedding, then recover both
scalar zero tests from the actual nonempty decoded docket. -/
open scoped Classical
noncomputable section
namespace CST2.V16ParseZeros
open DualRegister DualJournal V16Parse V16RankTapes V16RankComplete
open V16TailWords V16Rank V16Tail V16RankRead
set_option maxHeartbeats 4500000
set_option maxRecDepth 22000

variable {F : Type} [Field F]

theorem lift_zeros (K : Type) [Field K] [Algebra F K] {k b n Z : ℕ}
    (e : Fin k ≃ Tensor.Word Bool b) (D : Fin n → Fin k → F)
    (hd : RankFilter.Dist (lift K e D) Z) : CodeRank.scalarZeros D Z := by
  intro x hx
  by_contra! hz
  let y : HonestRun.Vec K b := fun w => algebraMap F K (x (e.symm w))
  have h : y = 0 := by
    refine hd (CodeRank.zeros D x) hz y 0 ?_
    intro i hi
    rw [V16Rank.row, map_zero]
    simpa only [CodeProject.encode, smul_eq_mul, map_sum, map_mul, map_zero, y,
      Equiv.symm_apply_apply] using congrArg (algebraMap F K) (CodeRank.mem_zeros.mp hi)
  apply hx
  funext j
  apply (algebraMap F K).injective
  simpa only [y, Equiv.symm_apply_apply, Pi.zero_apply, map_zero] using congrFun h (e j)

variable {Spec K Ω : Type} [Field K] [Fintype F] [Fintype K] [Fintype Ω]
    [Algebra F K] {p t : ℕ} [CharP F p]

omit [CharP F p] in
theorem sample_eq {b d : ℕ} {hp : p = 2013265921 ∨ p = 2130706433} {hb : b ≤ 32}
    {e : Fin p × Fin p ≃ F} {u : Block (2^b)} {a : Tape F (2^b) d}
    (h : complete hp hb e u a) : sample hp hb e d u = a := by
  funext i
  unfold sample
  rw [h i]
  rfl

theorem zeros (c : Config Spec F K p) (e : Fin p × Fin p ≃ F) (s : Blocks Ω)
    (h : Ω → Streams K) (entries : Ω → List (Wire F K t))
    (extras : Ω → Fin t → List Prop) (w : Ω) (j : Journal Spec)
    {a : First F} {v : Second F}
    (ha : complete c.prime (show 15 ≤ 32 by decide) e (s.first w) a)
    (hv : complete c.prime (show 13 ≤ 32 by decide) e (s.second w) v)
    (ne : entries w ≠ []) (ok : ¬ (output j (input c e s h entries extras w)).code) :
    CodeRank.scalarZeros (matrix 2048 (points F p 2 32768) a) 2283 ∧
    CodeRank.scalarZeros (matrix 256 (points F p 8 8192) v) 293 := by
  have good := of_not_not fun bad => ok ((code_iff j _).mpr ⟨ne,bad⟩)
  dsimp only [input] at good
  rw [sample_eq ha, sample_eq hv] at good
  exact ⟨lift_zeros K (bits 11) _ good.1, lift_zeros K (bits 8) _ good.2⟩

end CST2.V16ParseZeros

