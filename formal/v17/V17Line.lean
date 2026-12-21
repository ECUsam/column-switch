import V17LineRow
import V17Tilt

/-! Line-cluster experiment at the exact parameters of each tail. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.V17Line
open V17Core V17Groups V16Tail V16Lists
set_option maxHeartbeats 2800000
set_option maxRecDepth 9500

variable {F : Type} [Field F] [Fintype F]
    (a : Sheet) [NeZero a.n] (ready : Ready a) (six : a.p.b = 6)
    (x : Fin a.n → F) (hx : Function.Injective x) (hq : Fintype.card F ≤ 2^62)

omit [NeZero a.n] in
theorem step (v : Prior (Groups F a.k)) (b : Row F a.n a.d) (y : F)
    (p f : ℝ) (u : Groups F a.k → ℝ)
    (s : Slice (packed a.p.u) (hit x b y) (fun _ => 0) p f u) :
    0 < score x b y v.val ∧
    (((lineCost a).s:ℝ) * (p - (lineCost a).b/((lineCost a).m:ℝ)) -
      (((lineCost a).s:ℝ)+1) * f) * Real.log (Fintype.card F) ≤
        p * ((((lineCost a).s:ℝ)+1) * divg u v.val + Real.log (score x b y v.val)) := by
  have h := V17Tilt.two v u (W x b y) s.nonneg s.total (nonnegative x b y)
    (fun g h hg hh => positive x b y (s.support g hg) (s.support h hh))
  refine ⟨h.1,?_⟩
  have base := (gain x b y s).trans (mul_le_mul_of_nonneg_left h.2 s.pos.le)
  have hlog : 0 ≤ Real.log (Fintype.card F) := Real.log_nonneg
    (by exact_mod_cast Fintype.card_pos (α:=F))
  simp only [lineCost,Nat.cast_one,one_mul,one_add_one_eq_two]
  exact (mul_le_mul_of_nonneg_right
    (sub_le_self _ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (fee_nonneg x b y s))) hlog).trans base

def model : Model (Groups F a.k) (Row F a.n a.d) F (lineCost a) (Fintype.card F) where
  ok := packed a.p.u
  hit := V17Line.hit (d := a.d) (k := a.k) x
  fee _ _ := 0
  Z b y v := V17Line.score x b y v
  size := by
    simp only [lineCost,six,show 6-2=4 by decide]
    exact V17Groups.size F a.k
  card _ h := h.1
  nonneg _ _ _ := le_rfl
  zero v b y := V17Line.zero x b y v
  row := V17Line.row ready six x hx hq
  step := V17Line.step a x

end CST2.V17Line
