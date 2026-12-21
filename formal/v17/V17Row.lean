import V17RowScore
import V17RowDefs

/-! One fixed triple, including repeated messages. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.V17Row
open V16Tail ProductAverage
set_option maxHeartbeats 2700000
set_option maxRecDepth 7000
open V16Lists V17Core Real

variable {F : Type} [Field F] [Fintype F] {a : Sheet}

theorem positive (a : Sheet) (x : Fin a.n → F)
    (u v w : Fin a.k → F) (r : Row F a.n a.d) :
    0 < weight a x u v w r := by
  have h : (0:ℚ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  unfold weight ceiling
  split
  · split <;> positivity
  · split <;> positivity

omit [Field F] in
theorem upper (ok : Ready a) (hq : Fintype.card F ≤ 2^62) :
    (Fintype.card F:ℚ) ≤ ceiling a := by
  have h : (Fintype.card F:ℚ) ≤ 2^62 := by exact_mod_cast hq
  have hb := ok.theta
  exact h.trans (pow_le_pow_right₀ (by decide +kernel : (1:ℚ) ≤ 2) (by omega))

theorem unital (a : Sheet) : 1 ≤ rowUpper a := by
  unfold rowUpper rho
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

variable [NeZero a.n]

theorem vanishing (ok : Ready a) (hq : Fintype.card F ≤ 2^62)
    (x : Fin a.n → F) (hx : Function.Injective x) {u v : Fin a.k → F} (h : v ≠ u)
    (P : Row F a.n a.d → Prop) (hp : ∀ r, P r → mixed x u r = mixed x v r) :
    prob P * (Fintype.card F:ℚ) ≤ rowUpper a := by
  have ht := (mono P (fun r => mixed x (v-u) r = 0) (fun r hr => by rw [mixed_sub, hp r hr,sub_self])).trans
    (tap x hx (v-u) (sub_ne_zero.mpr h) a.d)
  have pos : (0:ℚ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  refine (mul_le_mul_of_nonneg_right ht pos.le).trans ?_
  rw [add_mul,one_div,inv_mul_cancel₀ pos.ne',mul_comm _ (Fintype.card F:ℚ)]
  have rate : 0 ≤ rho a ^ a.d := by unfold rho; positivity
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (upper ok hq) rate)) ?_
  unfold rowUpper ceiling rho
  exact le_add_of_nonneg_right (by positivity)

theorem triple (ok : Ready a) (hq : Fintype.card F ≤ 2^62)
    (x : Fin a.n → F) (hx : Function.Injective x) (u v w : Fin a.k → F) :
    avg (score a x u v w) ≤ (remCost a).c := by
  apply le_trans _ ok.coefficient
  by_cases h : wide (v-u) (w-u)
  · exact rank_two a hq x hx u v w h
  unfold score weight
  simp only [ite_eq_right h]
  rw [V17Row.indicator (hit a x u v w)]
  by_cases he : v = u ∧ w = u
  · rw [ite_eq_left he,mul_one]
    exact (prob_one _).trans (unital a)
  rw [ite_eq_right he]
  by_cases hv : v = u
  · exact vanishing ok hq x hx (u:=u) (v:=w) (fun hz => he ⟨hv,hz⟩) _
      (fun _ hw => hw.2)
  · exact vanishing ok hq x hx hv _ (fun _ hw => hw.1)

end CST2.V17Row
