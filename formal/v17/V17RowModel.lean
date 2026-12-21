import V17RowMass
import V17RowLog
import V17Tilt

/-! Remainder case of the list bound, instantiated on the actual
uniform row alphabet and triples of ordered messages with replacement. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.V17Row
open V16Tail ProductAverage
set_option maxHeartbeats 2700000
set_option maxRecDepth 7000
open V16Lists V17Core Real

theorem monotone_weight {X : Type} [Fintype X] (u : X → ℝ) (hn : ∀ x, 0 ≤ u x)
    {f g : X → ℝ} {L : ℝ} (h : ∀ x, 0 < u x → f x * L ≤ g x) :
    (∑ x, u x * f x)*L ≤ ∑ x, u x*g x := by
  rw [sum_mul]
  apply sum_le_sum
  intro x _
  rw [mul_assoc]
  rcases (hn x).eq_or_lt with he|he
  · rw [← he,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (h x he) he.le

variable {F : Type} [Field F] [Fintype F] {a : Sheet}

theorem step (ok : Ready a) (h : 1 < Fintype.card F) (hq : Fintype.card F ≤ 2^62)
    (x : Fin a.n → F) (v : Prior (Fin a.k → F)) (r : Row F a.n a.d) (y : F)
    (p f : ℝ) (m : (Fin a.k → F) → ℝ)
    (s : Slice (admissible a) (response a x r y) (fee a x r) p f m) :
    0 < Z a x r y v.val ∧
    (2 * (p - a.p.b/(a.p.m:ℝ)) - 3 * f) * Real.log (Fintype.card F) ≤
      p * (3 * divg m v.val + Real.log (Z a x r y v.val)) := by
  have tilt := V17Tilt.three v m (W a x r y) s.nonneg s.total (wnn a x r y) (by
    intro u t w hu ht hw
    have hh := And.intro (s.support u hu) (And.intro (s.support t ht) (s.support w hw))
    rw [W,ite_eq_left hh]
    exact_mod_cast positive a x u t w r)
  refine ⟨tilt.1, ?_⟩
  have nl : 0 ≤ log (Fintype.card F) :=
    log_nonneg (show (1:ℝ) ≤ Fintype.card F by exact_mod_cast h.le)
  apply le_trans (mul_le_mul_of_nonneg_right (estimate ok s) nl)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ s.pos.le
  apply le_trans _ tilt.2
  refine monotone_weight m s.nonneg ?_
  intro u hu
  refine monotone_weight m s.nonneg ?_
  intro t ht
  refine monotone_weight m s.nonneg ?_
  intro w hw
  have hh := And.intro (s.support u hu) (And.intro (s.support t ht) (s.support w hw))
  rw [W,ite_eq_left hh]
  exact lower ok h hq x r u t w

def model (a : Sheet) [NeZero a.n] (ok : Ready a)
    (h : 1 < Fintype.card F) (hq : Fintype.card F ≤ 2^62)
    (x : Fin a.n → F) (hx : Function.Injective x) :
    Model (Fin a.k → F) (Row F a.n a.d) F (remCost a) (Fintype.card F) where
  ok := admissible a
  hit := response a x
  fee := fee a x
  Z := Z a x
  size := by simp [remCost]
  card _ hR := hR.1
  nonneg r R _ := fee_nn a ok x r R
  zero := znn a x
  row := row_bound ok hq x hx
  step := by
    intro v r y p f m s
    simp only [remCost, Nat.cast_ofNat, show (2:ℝ)+1=3 by norm_num]
    exact step ok h hq x v r y p f m s

end CST2.V17Row
