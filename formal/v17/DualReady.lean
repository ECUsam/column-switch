import HybridOnline

/-! The deterministic extractor is invoked while the parser is ready.
Consequently its caller can prove work-query order from the fresh-link
checks. The event of bad order is already accounted for by the stop fee.
The algebraic budget and the simulation transfer remain unchanged. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.DualReady
open HybridExperiment HybridTargetsFrame HybridLocal HybridBudget
open HybridCharge WorkBudget ProductAverage OnlineLoss
set_option maxHeartbeats 4000000
set_option maxRecDepth 6500

section Experiment
variable {Ω X Spec W : Type} [Fintype Ω] [Nonempty Ω] [Fintype X]
    {p t S : ℕ} {r : Profile} {g : Gates Ω p t r} (v : View Spec X g)

def Safe (bad setup : Ω → Prop) : Prop :=
  ∀ w, ¬ setup w → Ready v.iv (v.logs w) → (∀ i, ¬ g.fail i w) → ¬ bad w

omit [Nonempty Ω] [Fintype X] in
/-- Compatibility of the old sufficient condition with the new premise. -/
theorem of_soundOff {bad setup : Ω → Prop} (h : Hybrid.SoundOff v bad setup) :
    Safe v bad setup := by
  intro w a c
  obtain ⟨snap,work⟩ := replay v w c
  exact h w a snap work

theorem simulated (bad setup : Ω → Prop)
    (hp : p = 2013265921 ∨ p = 2130706433) (h1 : 1 ≤ t) (ht : t ≤ 2^128)
    (hs : S ≤ reserve) (hsetup : prob setup ≤ setupCost)
    (safe : Safe v bad setup) :
    prob bad + (∑ w, sponge (t+S) (v.P w+S)) / Fintype.card Ω < limit*t/K := by
  let stop := fun w => ¬ Ready v.iv (v.logs w)
  let loss := fun w => ∃ i, g.fail i w
  have cover : ∀ w, bad w → setup w ∨ stop w ∨ loss w := by
    intro w hw
    by_cases a : setup w
    · exact .inl a
    by_cases c : Ready v.iv (v.logs w)
    · exact .inr (.inr (by
        by_contra no
        exact safe w a c (fun i fi => no ⟨i,fi⟩) hw))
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
  · rw [sum_const,card_univ,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ nc.ne']

theorem certified (exec : Exec W (t+S) 0) (out : Ω → W) (used : Ω → ℕ)
    (bad : W → Prop) (setup : Ω → Prop)
    (hp : p = 2013265921 ∨ p = 2130706433) (h1 : 1 ≤ t) (ht : t ≤ 2^128)
    (hs : S ≤ reserve) (matchLaw : Matches exec out used)
    (allocated : ∀ w, used w ≤ v.P w + S)
    (hsetup : prob setup ≤ setupCost)
    (safe : Safe v (fun w => bad (out w)) setup) :
    realProb exec bad < (843751/1000000)*t/K := by
  apply (transfer exec out used bad matchLaw).trans_lt
  refine lt_of_le_of_lt ?_ (simulated v _ _ hp h1 ht hs hsetup safe)
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (sum_le_sum fun w _ => Hybrid.coupling_mono (allocated w) ht hs) (Nat.cast_nonneg _))

theorem indexed (exec : Exec W (t+reserve) 0) (out : Ω → W) (used : Ω → ℕ)
    (bad : W → Prop) (code : Ω → Prop)
    (first : HybridLocalSetup.Rows Ω 32768 19)
    (second : HybridLocalSetup.Rows Ω 8192 15)
    (hp : p = 2013265921 ∨ p = 2130706433) (h1 : 1 ≤ t) (ht : t ≤ 2^128)
    (matchLaw : Matches exec out used) (allocated : ∀ w, used w ≤ v.P w + reserve)
    (hcode : prob code ≤ 14/2^160)
    (safe : Safe v (fun w => bad (out w))
      (fun w => code w ∨ HybridLocalSetup.anyLong p first w ∨ HybridLocalSetup.anyLong p second w)) :
    realProb exec bad < (843751/1000000)*t/K := by
  refine certified v exec out used bad _ hp h1 ht le_rfl matchLaw allocated ?_ safe
  let long := fun w => HybridLocalSetup.anyLong p first w ∨ HybridLocalSetup.anyLong p second w
  have h := StreamUnion.cover_three (fun w => code w ∨ long w) code long
    (fun _ => False) (Classical.arbitrary Ω) (fun _ => Or.imp_right Or.inl)
  have z : prob (fun _ : Ω => False) = 0 := by simp [prob]
  rw [z, add_zero] at h
  exact h.trans (add_le_add hcode (HybridLocalSetup.certified p hp first second).le)

end Experiment

open HybridOnline

variable {Y Spec W : Type} [Fintype Y] {p t : ℕ} {r : Profile}
    {g : Gates (Space Y t) p t r} (run : Run Spec g)
    {R D : Type} [Fintype R] [Fintype D] [Zero R] [Zero D]
    (mix : R → R ≃ R) (hr : Fintype.card R = 2^1344) (hd : Fintype.card D = 2^256)
    (ht : t ≤ 2^128) (program : PermProgram.Program (R × D) W)

theorem full [Nonempty Y] (out : Space Y t → W)
    (graph : Space Y t → PermLog.Log R D)
    (cells : PermCells.Nodes mix out run.P graph ∅
      (PermBridge.strategy mix hr hd ht program) univ)
    (bad : W → Prop) (setup : Space Y t → Prop)
    (hp : p = 2013265921 ∨ p = 2130706433) (h1 : 1 ≤ t)
    (hsetup : prob setup ≤ 14/2^160)
    (safe : Safe (view run) (fun w => bad (out w)) setup) :
    PermBridge.mass t program bad < (843751/1000000)*t/WorkBudget.K := by
  rw [PermBridge.exact_mass mix hr hd ht program]
  have matched := OnlineCells.realize (PermCells.certify cells)
  exact certified (S:=0) (view run) _ out run.P bad setup hp h1 ht
    (Nat.zero_le _) matched (fun _ => le_rfl)
    (hsetup.trans (by decide +kernel)) safe

end CST2.DualReady
