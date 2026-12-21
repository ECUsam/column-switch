import HybridExperiment
import HybridLocalSetup
import OnlineLoss

/-!
Hybrid Rev2, Theorem 5.2 at the finite-experiment interface.
For one fixed instance, a single uniform sample space carries the parsed
compression log, the gate filtration and the simulated transcript. No
independence between their counts is used. The caller must supply the
simulation law, the setup estimate, and the deterministic extraction
argument outside the listed events. These are explicit proof parameters.
-/
open Finset
open scoped Classical
noncomputable section
namespace CST2.Hybrid
open HybridExperiment HybridTargetsFrame HybridLocal HybridBudget
open HybridCharge WorkBudget ProductAverage OnlineLoss
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

variable {Ω X Spec W : Type} [Fintype Ω] [Nonempty Ω] [Fintype X]
    {p t S : ℕ} {r : Profile} {g : Gates Ω p t r} (v : View Spec X g)

/-- For a given trace, only these premises need to be used by a
deterministic extractor. All openings share the same prefix lookup. -/
def SoundOff (bad setup : Ω → Prop) : Prop :=
  ∀ w, ¬ setup w → Snapshot v w → Receipts v w → (∀ i, ¬ g.fail i w) → ¬ bad w

theorem simulated (bad setup : Ω → Prop)
    (hp : p = 2013265921 ∨ p = 2130706433) (h1 : 1 ≤ t) (ht : t ≤ 2^128)
    (hs : S ≤ reserve) (hsetup : prob setup ≤ setupCost)
    (safe : SoundOff v bad setup) :
    prob bad + (∑ w, sponge (t+S) (v.P w+S)) / Fintype.card Ω < limit*t/K := by
  let stop := fun w => ¬ Ready v.iv (v.logs w)
  let loss := fun w => ∃ i, g.fail i w
  have cover : ∀ w, bad w → setup w ∨ stop w ∨ loss w := by
    intro w hw
    by_cases a : setup w
    · exact .inl a
    by_cases c : Ready v.iv (v.logs w)
    · obtain ⟨snap,work⟩ := replay v w c
      exact .inr (.inr (by
        by_contra no
        exact safe w a snap work (fun i fi => no ⟨i,fi⟩) hw))
    · exact .inr (.inl c)
  have risk := (StreamUnion.cover_three bad setup stop loss (Classical.arbitrary Ω) cover).trans
    (add_le_add hsetup (add_le_add (tree_bound v) (gate_bound g)))
  refine lt_of_le_of_lt (add_le_add_left risk _) (lt_of_le_of_lt ?_ (finish h1))
  rw [add_assoc, ← add_div, ← add_div, ← sum_add_distrib, ← sum_add_distrib]
  apply add_le_add_right
  have nc : (0:ℚ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  refine (div_le_div_of_nonneg_right (sum_le_sum (s:=univ) (g:=fun _ : Ω => (t:ℚ)*unit)
    (fun w _ => ?_)) nc.le).trans ?_
  · obtain ⟨size,work⟩ := counts v w
    rw [add_right_comm]
    exact path r hp h1 ht hs (v.keys w) size work
  · rw [sum_const,card_univ,nsmul_eq_mul,mul_comm, mul_div_cancel_right₀ _ nc.ne']

theorem coupling_mono {i j : ℕ} (h : i ≤ j) (ht : t ≤ 2^128) (hs : S ≤ reserve) :
    sponge (t+S) i ≤ sponge (t+S) j := by
  have hd := constants.1.trans_le (denom_lower ht hs)
  have le : (i:ℚ) ≤ j := Nat.cast_le.mpr h
  exact div_le_div_of_nonneg_right
    (mul_le_mul le (add_le_add_left le _) (add_nonneg (Nat.cast_nonneg _) zero_le_one)
      (Nat.cast_nonneg _)) hd.le

/-- Joint finite simulation. The permutation transfer is applied before
averaging counts. This conclusion is about the real branch of exec. -/
theorem certified (exec : Exec W (t+S) 0) (out : Ω → W) (used : Ω → ℕ)
    (bad : W → Prop) (setup : Ω → Prop)
    (hp : p = 2013265921 ∨ p = 2130706433) (h1 : 1 ≤ t) (ht : t ≤ 2^128)
    (hs : S ≤ reserve) (matchLaw : Matches exec out used)
    (allocated : ∀ w, used w ≤ v.P w + S)
    (hsetup : prob setup ≤ setupCost)
    (safe : SoundOff v (fun w => bad (out w)) setup) :
    realProb exec bad < (843751/1000000)*t/K := by
  apply (transfer exec out used bad matchLaw).trans_lt
  refine lt_of_le_of_lt ?_ (simulated v _ _ hp h1 ht hs hsetup safe)
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (sum_le_sum fun w _ => coupling_mono (allocated w) ht hs) (Nat.cast_nonneg _))

/-- Indexed setup. The two generators may share randomness. Only the
marginal laws specified in Rows are needed for rejection overflow. -/
theorem indexed (exec : Exec W (t+reserve) 0) (out : Ω → W) (used : Ω → ℕ)
    (bad : W → Prop) (code : Ω → Prop)
    (first : HybridLocalSetup.Rows Ω 32768 19)
    (second : HybridLocalSetup.Rows Ω 8192 15)
    (hp : p = 2013265921 ∨ p = 2130706433) (h1 : 1 ≤ t) (ht : t ≤ 2^128)
    (matchLaw : Matches exec out used) (allocated : ∀ w, used w ≤ v.P w + reserve)
    (hcode : prob code ≤ 14/2^160)
    (safe : SoundOff v (fun w => bad (out w))
      (fun w => code w ∨ HybridLocalSetup.anyLong p first w ∨ HybridLocalSetup.anyLong p second w)) :
    realProb exec bad < (843751/1000000)*t/K := by
  refine certified v exec out used bad _ hp h1 ht le_rfl matchLaw allocated ?_ safe
  let long := fun w => HybridLocalSetup.anyLong p first w ∨ HybridLocalSetup.anyLong p second w
  have h := StreamUnion.cover_three (fun w => code w ∨ long w) code long
    (fun _ => False) (Classical.arbitrary Ω) (fun _ => Or.imp_right Or.inl)
  have z : prob (fun _ : Ω => False) = 0 := by simp [prob]
  rw [z, add_zero] at h
  exact h.trans (add_le_add hcode (HybridLocalSetup.certified p hp first second).le)

end CST2.Hybrid
