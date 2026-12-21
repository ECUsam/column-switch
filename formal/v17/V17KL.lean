import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset Real
open scoped Classical
noncomputable section
namespace CST2.V17KL
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000
variable {X W : Type} [Fintype X] [Fintype W]

/-! The mixture test has a common next distribution. A strict
hypograph in log-likelihood space gives a separating hyperplane
in witness space. Its nonnegative coefficients form the adversarial
mixture. Positive smoothing costs an arbitrarily small fixed gap. -/

def KL (u v : X → ℝ) := ∑ x, u x * Real.log (u x / v x)

def mix (P : W → X → ℝ) (a : W → ℝ) (x : X) := ∑ w, a w * P w x

def pay (P : W → X → ℝ) (r : X → ℝ) (w : W) := ∑ x, P w x * r x

def affordable (p r : X → ℝ) := ∑ x, p x * exp (r x) ≤ 1

def lower (P : W → X → ℝ) (p : X → ℝ) : Set (W → ℝ) :=
  {y | ∃ r : X → ℝ, affordable p r ∧ ∀ w, y w < pay P r w}

theorem lower_open (P : W → X → ℝ) (p : X → ℝ) : IsOpen (lower P p) := by
  have eq : lower P p = ⋃ (r : X → ℝ) (_ : affordable p r),
      ⋂ w, {y : W → ℝ | y w < pay P r w} := by
    ext y
    simp only [lower, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, exists_prop]
  rw [eq]
  exact isOpen_iUnion fun r => isOpen_iUnion fun _ =>
    isOpen_iInter_of_finite fun w => isOpen_lt (continuous_apply w) continuous_const

omit [Fintype W] in
theorem lower_convex (P : W → X → ℝ) (p : X → ℝ) (pos : ∀ x, 0 < p x) :
    Convex ℝ (lower P p) := by
  rintro y ⟨r,hr,yr⟩ z ⟨s,hs,zs⟩ a b ha hb hab
  refine ⟨(fun x => a * r x + b * s x),?_,?_⟩
  · unfold affordable at *
    calc
      _ ≤ ∑ x, (a * (p x * exp (r x)) + b * (p x * exp (s x))) := by
        refine sum_le_sum fun x _ => ?_
        have h : exp (a * r x + b * s x) ≤ a * exp (r x) + b * exp (s x) :=
          convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
        exact (mul_le_mul_of_nonneg_left h (pos x).le).trans_eq (by ring)
      _ ≤ 1 := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        nlinarith [mul_le_mul_of_nonneg_left hr ha, mul_le_mul_of_nonneg_left hs hb]
  · intro w
    have hm : pay P (fun x => a * r x + b * s x) w = a * pay P r w + b * pay P s w := by
      rw [pay,pay,pay,mul_sum,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun x _ => by ring
    rw [hm,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    rcases ha.eq_or_lt with h|h
    · exact add_lt_add_of_le_of_lt (by simp [← h]) (mul_lt_mul_of_pos_left (zs w) (by linarith))
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (yr w) h)
        (mul_le_mul_of_nonneg_left (zs w).le hb)

theorem normalized {T : Set (W → ℝ)} {target : W → ℝ}
    (down : ∀ y ∈ T, ∀ v : W → ℝ, (∀ w, v w ≤ y w) → v ∈ T)
    (live : T.Nonempty) (cv : Convex ℝ T) (op : IsOpen T) (out : target ∉ T) :
    ∃ a : W → ℝ, (∀ w, 0 ≤ a w) ∧ (∑ w, a w = 1) ∧
      ∀ y ∈ T, ∑ w, a w * y w < ∑ w, a w * target w := by
  obtain ⟨f,hf⟩ := geometric_hahn_banach_open_point cv op out
  obtain ⟨z,hz⟩ := live
  let e := fun w : W => (Pi.single w (1 : ℝ) : W → ℝ)
  have basis (v : W → ℝ) : ∑ w, f (e w) * v w = f v := by
    have id : ∑ w, v w • e w = v := by
      funext i
      refine (Finset.sum_apply (M:=fun _ : W => ℝ) i univ (fun w => v w • e w)).trans ?_
      rw [sum_eq_single i]
      · simp [e]
      · intro j _ hj
        simp [e, Ne.symm hj]
      · simp
    calc
      _ = f (∑ w, v w • e w) := by
        rw [map_sum]
        exact sum_congr rfl fun w _ => by rw [map_smul,smul_eq_mul,mul_comm]
      _ = _ := congrArg f id
  have pos (i : W) : 0 ≤ f (e i) := by
    by_contra! hn
    let t := (f target - f z) / (-f (e i))
    have ht : 0 < t := div_pos (sub_pos.mpr (hf z hz)) (neg_pos.mpr hn)
    have v := hf (z - t • e i) (down z hz _ fun w => by
      have he : 0 ≤ e i w := by simp [e, Pi.single_apply]; split <;> norm_num
      exact sub_le_self _ (mul_nonneg ht.le he))
    rw [map_sub,map_smul,smul_eq_mul] at v
    have eq : t * (- f (e i)) = f target - f z := div_mul_cancel₀ _ (neg_pos.mpr hn).ne'
    linarith
  have hp : 0 < ∑ w, f (e w) := by
    apply sum_pos' (fun w _ => pos w)
    by_contra! h
    have zero (w : W) : f (e w) = 0 := le_antisymm (h w (mem_univ _)) (pos w)
    have hz' (v : W → ℝ) : f v = 0 := by rw [← basis]; simp [zero]
    exact (hf z hz).ne ((hz' _).trans (hz' _).symm)
  let c := (∑ w, f (e w))⁻¹
  have hc : 0 < c := inv_pos.mpr hp
  refine ⟨fun w => c * f (e w),fun w => mul_nonneg hc.le (pos w),?_,?_⟩
  · rw [← mul_sum]
    exact inv_mul_cancel₀ hp.ne'
  · intro y hy
    simp only [mul_assoc,← mul_sum,basis]
    exact mul_lt_mul_of_pos_left (hf y hy) hc


theorem smooth (p u : X → ℝ) (pos : ∀ x, 0 < p x) (bound : ∑ x, p x ≤ 1)
    (hn : ∀ x, 0 ≤ u x) (hs : ∑ x, u x = 1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ r, affordable p r ∧ KL u p - δ ≤ ∑ x, u x * r x := by
  let a := exp (-δ)
  have ha : 0 < a := exp_pos _
  have hb : 0 < 1 - a := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ))
  let v := fun x => a * (u x / p x) + (1-a)
  have hv (x : X) : 0 < v x := add_pos_of_nonneg_of_pos
    (mul_nonneg ha.le (div_nonneg (hn x) (pos x).le)) hb
  refine ⟨fun x => log (v x),?_,?_⟩
  · unfold affordable
    calc
      _ = ∑ x, (a * u x + (1-a)*p x) := by
        refine sum_congr rfl fun x _ => ?_
        rw [exp_log (hv x)]
        unfold v
        rw [mul_add,mul_left_comm (p x) a,mul_div_cancel₀ _ (pos x).ne',mul_comm (p x)]
      _ ≤ 1 := by
        rw [sum_add_distrib,← mul_sum,← mul_sum,hs]
        linarith [mul_le_mul_of_nonneg_left bound hb.le]
  · calc
      KL u p - δ = ∑ x, u x * (log (u x / p x) - δ) := by
        simp only [KL,mul_sub,sum_sub_distrib,← sum_mul,hs,one_mul]
      _ ≤ _ := by
        refine sum_le_sum fun x _ => ?_
        rcases (hn x).eq_or_lt with h|h
        · simp only [← h,zero_mul,le_refl]
        apply mul_le_mul_of_nonneg_left _ h.le
        have hq := div_pos h (pos x)
        calc
          _ = log (a * (u x / p x)) := by rw [log_mul ha.ne' hq.ne']; unfold a; rw [log_exp]; ring
          _ ≤ log (v x) := log_le_log (mul_pos ha hq) (le_add_of_nonneg_right hb.le)

theorem pay_mix (P : W → X → ℝ) (a : W → ℝ) (r : X → ℝ) :
    ∑ w, a w * pay P r w = ∑ x, mix P a x * r x := by
  simp only [pay,mix,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

theorem total (P : W → X → ℝ) (hp : ∀ w, ∑ x, P w x = 1) (a : W → ℝ)
    (ha : ∑ w, a w = 1) : ∑ x, mix P a x = 1 := by
  unfold mix
  rw [sum_comm]
  simp only [← mul_sum,hp,mul_one,ha]

theorem update (P : W → X → ℝ) (prior : X → ℝ) (gain : W → ℝ)
    (hn : ∀ w x, 0 ≤ P w x) (hp : ∀ w, ∑ x, P w x = 1)
    (hpos : ∀ x, 0 < prior x) (hs : ∑ x, prior x ≤ 1)
    (bound : ∀ a : W → ℝ, (∀ w, 0 ≤ a w) → ∑ w, a w = 1 →
      ∑ w, a w * gain w ≤ KL (mix P a) prior)
    (ε : ℝ) (he : 0 < ε) :
    ∃ v : X → ℝ, (∀ x, 0 < v x) ∧ (∑ x, v x ≤ 1) ∧
      ∀ w, gain w ≤ (∑ x, P w x * log (v x / prior x)) + ε := by
  let g := fun w => gain w - ε
  have down : ∀ y ∈ lower P prior, ∀ v : W → ℝ, (∀ w, v w ≤ y w) → v ∈ lower P prior := by
    rintro y ⟨r,hr,hy⟩ v hv
    exact ⟨r,hr,fun w => (hv w).trans_lt (hy w)⟩
  have live : (lower P prior).Nonempty := by
    refine ⟨fun _ => -1,fun _ => 0,?_,?_⟩
    · simpa [affordable] using hs
    · intro w; simp [pay]
  have good : g ∈ lower P prior := by
    by_contra h
    obtain ⟨a,ha,hta,sep⟩ := normalized down live (lower_convex P prior hpos)
      (lower_open P prior) h
    have nh (x : X) : 0 ≤ mix P a x :=
      sum_nonneg fun w _ => mul_nonneg (ha w) (hn w x)
    obtain ⟨r,hr,near⟩ := smooth prior _ hpos hs nh (total P hp a hta) (ε/2) (by linarith)
    have less := sep (fun w => pay P r w - ε/2) ⟨r,hr,fun _ => by linarith⟩
    simp only [g,mul_sub,sum_sub_distrib,← sum_mul,hta,pay_mix] at less
    linarith [bound a ha hta]
  obtain ⟨r,hr,hg⟩ := good
  refine ⟨fun x => prior x * exp (r x),fun x => mul_pos (hpos x) (exp_pos _),hr,?_⟩
  intro w
  have eq (x : X) : log (prior x * exp (r x) / prior x) = r x := by
    rw [mul_div_cancel_left₀ _ (hpos x).ne',log_exp]
  simp only [eq]
  exact (sub_lt_iff_lt_add.mp (hg w)).le

end CST2.V17KL
