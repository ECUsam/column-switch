import V17RowPivot
import V17RowPair

/-! The two independent directions have conditional cost one away
from the rank-deficient projections. Charge the flat and rank-one
parts separately before summing over the sampled indices. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.V17Row
open V16Tail ProductAverage
set_option maxHeartbeats 2700000
set_option maxRecDepth 7000

open V16Lists

variable {F : Type} [Field F] [Fintype F] {a : Sheet}
    (x : Fin a.n → F) (u v w : Fin a.k → F)

def ceiling (a : Sheet) : ℚ := 2^((62*a.theta64+63)/64)

def weight (a : Sheet) (x : Fin a.n → F) (u v w : Fin a.k → F) (r : Row F a.n a.d) : ℚ :=
  if wide (v-u) (w-u) then
    if flat (view x (v-u) r.1) (view x (w-u) r.1) then ceiling a else (Fintype.card F:ℚ)^2
  else if v = u ∧ w = u then 1 else Fintype.card F

def hit (a : Sheet) (x : Fin a.n → F) (u v w : Fin a.k → F) (r : Row F a.n a.d) : Prop :=
  mixed x u r = mixed x v r ∧ mixed x u r = mixed x w r

def score (a : Sheet) (x : Fin a.n → F) (u v w : Fin a.k → F) (r : Row F a.n a.d) : ℚ :=
  if hit a x u v w r then weight a x u v w r else 0

omit [Fintype F] in
theorem hit_iff (a : Sheet) (x : Fin a.n → F) (u v w : Fin a.k → F)
    (t : Fin a.d → Fin a.n) (y : Fin a.d → F) :
    hit a x u v w (t,y) ↔
    dots (view x (v-u) t) y = 0 ∧ dots (view x (w-u) t) y = 0 := by
  change hit a x u v w (t,y) ↔ mixed x (v-u) (t,y) = 0 ∧ mixed x (w-u) (t,y) = 0
  rw [hit,mixed_sub,mixed_sub,sub_eq_zero,sub_eq_zero]
  exact and_congr eq_comm eq_comm

theorem price (a : Sheet) (x : Fin a.n → F) (u v w : Fin a.k → F)
    (h : wide (v-u) (w-u)) (t : Fin a.d → Fin a.n) :
    avg (fun y => score a x u v w (t,y)) ≤
    1 + (if flat (view x (v-u) t) (view x (w-u) t) then ceiling a else 0) +
      (if singular x (v-u) (w-u) t then (Fintype.card F:ℚ) else 0) := by
  let c := view x (v-u) t
  let e := view x (w-u) t
  let q := (Fintype.card F:ℚ)
  have hq : 0 ≤ q := Nat.cast_nonneg _
  have h0 : 0 ≤ ceiling a := by unfold ceiling; positivity
  simp only [score,weight,ite_eq_left h]
  have he : (fun y => hit a x u v w (t,y)) =
      (fun y => dots c y = 0 ∧ dots e y = 0) :=
    funext fun y => propext (hit_iff a x u v w t y)
  rw [indicator (fun y => hit a x u v w (t,y)) (if flat c e then ceiling a else (Fintype.card F:ℚ)^2),he]
  by_cases ha : flat c e
  · rw [ite_eq_left ha,ite_eq_left ha]
    exact (mul_le_mul_of_nonneg_right (prob_one _) h0).trans (by
      split <;> linarith)
  rw [ite_eq_right ha,ite_eq_right ha]
  by_cases hw : wide c e
  · exact (two hw).trans (by split <;> linarith)
  · rw [ite_eq_left (show singular x (v-u) (w-u) t from ⟨hw,ha⟩),pow_two,← mul_assoc]
    apply (mul_le_mul_of_nonneg_right (one ha) hq).trans
    linarith

variable [NeZero a.n]

theorem rank_two (a : Sheet) [NeZero a.n] (hq : Fintype.card F ≤ 2^62)
    (x : Fin a.n → F) (hx : Function.Injective x) (u v w : Fin a.k → F)
    (h : wide (v-u) (w-u)) : avg (score a x u v w) ≤ rowUpper a := by
  have hv := different h
  have hp : prob (fun t : Fin a.d → Fin a.n => flat (view x (v-u) t) (view x (w-u) t))
      ≤ rho a^a.d := by
    have hc := vanish_many (I:=Fin a.d) x hx _ hv
      (fun t => flat (view x (v-u) t) (view x (w-u) t))
      (fun _ hr i => congrFun hr.1 i)
    rw [Fintype.card_fin] at hc
    exact hc
  have hh := blend (score a x u v w) _ _ (by unfold ceiling; positivity) (Nat.cast_nonneg _)
    hp (bad_basis x hx h a.d) (price a x u v w h)
  apply hh.trans
  have hc : (Fintype.card F:ℚ) ≤ 2^62 := by exact_mod_cast hq
  have hr : 0 ≤ (a.d:ℚ) * rho a ^ (a.d-1) := by unfold rho; positivity
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc hr)).trans_eq ?_
  unfold rowUpper ceiling rho
  ring

end CST2.V17Row
