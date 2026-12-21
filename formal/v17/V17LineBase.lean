import V17Core
import V17Groups

/-! A conditional group hit is represented by one member that actually
hits the center. Disjointness transfers a point-mass cap to the
probability of equal representatives after conditioning. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.V17Line
open V17Core V17Groups V16Tail
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

variable {F : Type} [Field F] {k n d : ℕ}

def packed (m : ℕ) (R : Finset (Groups F k)) :=
  R.card = m ∧ ∀ g ∈ R, ∀ f ∈ R, g ≠ f → Disjoint g.val f.val

def hit (x : Fin n → F) (b : Row F n d) (y : F) (g : Groups F k) :=
  ∃ z ∈ g.val, mixed x z b = y

variable (x : Fin n → F) (b : Row F n d) (y : F)

def rep (g : Groups F k) : Fin k → F :=
  if h : hit x b y g then Classical.choose h
  else Classical.choose (show g.val.Nonempty from card_pos.mp (by rw [g.property.1]; decide))

theorem member (g : Groups F k) : rep x b y g ∈ g.val := by
  rw [rep]
  split
  · rename_i h
    exact (Classical.choose_spec h).1
  · exact Classical.choose_spec _

theorem matches_hit {g : Groups F k} (h : hit x b y g) : mixed x (rep x b y g) b = y := by
  rw [rep,dite_eq_left h]
  exact (Classical.choose_spec h).2

def same (g f : Groups F k) := rep x b y f = rep x b y g

theorem unique_rep (g : Groups F k) {m : ℕ} {R : Finset (Groups F k)}
    (h : packed m R) :
    (R.filter (same x b y g)).card ≤ 1 := by
  apply card_le_one.mpr
  intro f hf l hl
  by_contra ne
  obtain ⟨hf,eqf⟩ := mem_filter.mp hf
  obtain ⟨hl,eql⟩ := mem_filter.mp hl
  have e : rep x b y f = rep x b y l := Eq.trans eqf (Eq.symm eql)
  exact disjoint_left.mp (h.2 f hf l hl ne) (member x b y f) (e.symm ▸ member x b y l)

variable [Fintype F]

def W (g f : Groups F k) : ℝ :=
  if hit x b y g ∧ hit x b y f then
    (if same x b y g f then 1 else (Fintype.card F:ℝ)) else 0

theorem positive {g f : Groups F k} (hg : hit x b y g) (hf : hit x b y f) :
    0 < W x b y g f := by
  rw [W,ite_eq_left (And.intro hg hf)]
  split
  · exact zero_lt_one
  · exact Nat.cast_pos.mpr Fintype.card_pos

theorem nonnegative (g f : Groups F k) : 0 ≤ W x b y g f := by
  rw [W]
  split
  · rename_i h
    exact (positive x b y h.1 h.2).le.trans_eq (by rw [W,ite_eq_left h])
  · exact le_rfl

def score (v : Groups F k → ℝ) :=
  ∑ g, v g * ∑ f, v f * W x b y g f

theorem zero (v : Prior (Groups F k)) : 0 ≤ score x b y v.val :=
  sum_nonneg fun g _ => mul_nonneg (v.pos g).le
    (sum_nonneg fun f _ => mul_nonneg (v.pos f).le (nonnegative x b y g f))

variable {m : ℕ} {p fee : ℝ} {u : Groups F k → ℝ}
    (s : Slice (packed m) (hit x b y) (fun _ => 0) p fee u)

include s

theorem cap (g : Groups F k) :
    p * (∑ f, if same x b y g f then u f else 0) ≤ 1/(m:ℝ) := by
  have h := s.cap (same x b y g) (1/(m:ℝ)) 0 1 zero_le_one (by
    intro R hR
    rw [one_mul,zero_mul,add_zero,hR.1]
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast unique_rep x b y g hR) (Nat.cast_nonneg _))
  simpa only [one_mul,zero_mul,add_zero] using h

theorem log_pair (g : Groups F k) (hg : hit x b y g) :
    (p - 1/(m:ℝ)) * Real.log (Fintype.card F) ≤
      p * ∑ f, u f * Real.log (W x b y g f) := by
  have eq (f : Groups F k) :
      u f * Real.log (W x b y g f) =
        (u f - (if same x b y g f then u f else 0)) * Real.log (Fintype.card F) := by
    by_cases hf : 0 < u f
    · rw [W,ite_eq_left (And.intro hg (s.support f hf))]
      split <;> simp
    · have hz := le_antisymm (not_lt.mp hf) (s.nonneg f)
      simp [hz]
  simp only [eq,← sum_mul,sum_sub_distrib,s.total,← mul_assoc,mul_sub,mul_one]
  have hlog : 0 ≤ Real.log (Fintype.card F) := Real.log_nonneg
    (by exact_mod_cast Fintype.card_pos (α:=F))
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left (cap x b y s g) p) hlog

theorem gain :
    (p - 1/(m:ℝ)) * Real.log (Fintype.card F) ≤
      p * ∑ g, u g * ∑ f, u f * Real.log (W x b y g f) := by
  let z := (p - 1/(m:ℝ)) * Real.log (Fintype.card F)
  calc
    z = ∑ g, u g * z := by rw [← sum_mul,s.total,one_mul]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro g _
      rw [mul_left_comm p]
      by_cases h : 0 < u g
      · exact mul_le_mul_of_nonneg_left (log_pair x b y s g (s.support g h)) h.le
      · simp [le_antisymm (not_lt.mp h) (s.nonneg g)]

theorem fee_nonneg : 0 ≤ fee := by
  have h := s.cap (fun _ => False) 0 1 0 le_rfl (by intros; simp)
  simpa using h

end CST2.V17Line
