import V17LineBase
import V17RowPair

/-! Sum over the six choices on each side of a pair. For fixed
members there is at most one possible center, even when both
representatives coincide. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.V17Line
open V17Core V17Groups V16Tail V16Lists
set_option maxHeartbeats 3500000
set_option maxRecDepth 9500

variable {F : Type} [Field F] [Fintype F] {k n d : ℕ}

def atom (x : Fin n → F) (b : Row F n d) (y : F) (u v : Fin k → F) : ℝ :=
  if mixed x u b = y then
    ((if mixed x u b = mixed x v b then V17Row.pairWeight u v else 0 : ℚ) : ℝ)
  else 0

theorem atom_nonneg (x : Fin n → F) (b : Row F n d) (y : F) (u v : Fin k → F) :
    0 ≤ atom x b y u v := by
  unfold atom V17Row.pairWeight
  split_ifs <;> positivity

theorem major (x : Fin n → F) (b : Row F n d) (y : F) (g h : Groups F k) :
    W x b y g h ≤ ∑ u ∈ g.val, ∑ v ∈ h.val, atom x b y u v := by
  by_cases yes : hit x b y g ∧ hit x b y h
  · refine le_trans ?_ (single_le_sum (f:=fun u => ∑ v ∈ h.val, atom x b y u v)
      (fun _ _ => sum_nonneg fun _ _ => atom_nonneg ..) (member x b y g))
    refine le_trans ?_ (single_le_sum (f:=atom x b y (rep x b y g))
      (fun _ _ => atom_nonneg ..) (member x b y h))
    have h₁ := matches_hit x b y yes.1
    have h₂ := matches_hit x b y yes.2
    rw [W,ite_eq_left yes,atom,ite_eq_left h₁,ite_eq_left (h₁.trans h₂.symm)]
    by_cases he : rep x b y h = rep x b y g <;> simp [same,he,V17Row.pairWeight]
  · rw [W,ite_eq_right yes]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => atom_nonneg ..

theorem exchange {B Y Z : Type} [Fintype B] [Fintype Y] (R : Finset Z)
    (f : Z → B → Y → ℝ) :
    (∑ b, ∑ y, ∑ z ∈ R, f z b y) = ∑ z ∈ R, ∑ b, ∑ y, f z b y := by
  have r (b : B) : (∑ y, ∑ z ∈ R, f z b y) = ∑ z ∈ R, ∑ y, f z b y := sum_comm
  simp only [r]
  exact sum_comm

variable {a : Sheet} [NeZero a.n] (ready : Ready a)
  (six : a.p.b = 6) (x : Fin a.n → F) (hx : Function.Injective x) (hq : Fintype.card F ≤ 2^62)

include ready hx hq

theorem center (u v : Fin a.k → F) :
    (∑ b : Row F a.n a.d, ∑ y, atom x b y u v) ≤ 2 * Fintype.card (Row F a.n a.d) := by
  have p := V17Row.pair ready hq x hx u v
  rw [V17Row.avg,div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)] at p
  simp only [atom,Finset.sum_ite_eq,mem_univ,ite_true,← Rat.cast_sum]
  exact_mod_cast p

theorem per_pair (g h : Groups F a.k) :
    (∑ b : Row F a.n a.d, ∑ y, W x b y g h) ≤ 72 * Fintype.card (Row F a.n a.d) := by
  refine le_trans (sum_le_sum fun b _ => sum_le_sum fun y _ => major x b y g h) ?_
  rw [exchange g.val (fun u b y => ∑ v ∈ h.val, atom x b y u v)]
  calc
    _ ≤ ∑ _u ∈ g.val, ∑ _v ∈ h.val, 2 * (Fintype.card (Row F a.n a.d):ℝ) := by
      apply sum_le_sum
      intro u _
      rw [exchange h.val (fun v b y => atom x b y u v)]
      exact sum_le_sum fun v _ => center ready x hx hq u v
    _ = _ := by
      rw [sum_const,sum_const,g.property.1,h.property.1,nsmul_eq_mul,nsmul_eq_mul]
      norm_num
      ring

omit ready hx hq in
theorem budget {B Y Z : Type} [Fintype B] [Fintype Y] [Fintype Z]
    (v : Prior Z) (f : Z → B → Y → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ z, (∑ b, ∑ y, f z b y) ≤ c) :
    (∑ b, ∑ y, ∑ z, v.val z * f z b y) ≤ c := by
  rw [exchange univ (fun z b y => v.val z * f z b y)]
  calc
    _ ≤ ∑ z, v.val z * c := by
      refine sum_le_sum fun z _ => ?_
      simp only [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (h z) (v.pos z).le
    _ ≤ c := by rw [← sum_mul]; exact mul_le_of_le_one_left hc v.total

include six in
theorem row (v : Prior (Groups F a.k)) :
    (∑ b : Row F a.n a.d, ∑ y, score x b y v.val) ≤
      ((lineCost a).c:ℝ) * Fintype.card (Row F a.n a.d) := by
  have he : ((lineCost a).c:ℝ) = 72 := by rw [lineCost]; simp only [six]; norm_num
  rw [he]
  apply budget v (fun g (b : Row F a.n a.d) y => ∑ f, v.val f * W x b y g f) _ (by positivity)
  intro g
  exact budget v (fun f b y => W x b y g f) _ (by positivity) (per_pair ready x hx hq g)
end CST2.V17Line
