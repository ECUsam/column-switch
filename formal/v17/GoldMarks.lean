import GoldTriple
import GoldMoment

/-! The marking expression on a single ordered triple. The six mixed
terms have one double mark, one left-only mark and one right-only mark.
The next four terms remove triples for which all marked pairs are double. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.GoldMarks
open GoldGap GoldTriple GoldMoment
set_option maxHeartbeats 5300000
set_option maxRecDepth 7500

variable {X : Type}
def mon (f g h : X → ℚ) (x y z : X) := f x*g y*h z

theorem factor (s : Finset X) (f g h : X → ℚ) :
    all3 s (mon f g h) = (∑ x ∈ s, f x)*(∑ x ∈ s, g x)*(∑ x ∈ s, h x) := by
  simp only [all3,mon,← mul_sum,← sum_mul]

def pairs (u : X → ℚ) (x y z : X) :=
  mon u u 1 x y z + mon u 1 u x y z + mon 1 u u x y z

def majority (u : X → ℚ) (x y z : X) := pairs u x y z - 2*mon u u u x y z

def mixed (v l r : X → ℚ) (x y z : X) :=
  mon v l r x y z + mon v r l x y z + mon l v r x y z +
    mon l r v x y z + mon r l v x y z + mon r v l x y z

def formula (l r v : X → ℚ) (x y z : X) :=
  let o := 1-l-r+v
  majority l x y z + majority r x y z - majority v x y z -
    mixed v (l-v) (r-v) x y z - (mon v v v x y z +
      mon v v o x y z + mon v o v x y z + mon o v v x y z) + D/3*pairs v x y z

theorem count (s : Finset X) (hc : s.card = 220000) (l r v : X → ℚ) :
    all3 s (formula l r v) =
      M^3*localScore ((∑ x ∈ s, l x)/M) ((∑ x ∈ s, r x)/M) ((∑ x ∈ s, v x)/M) := by
  have hm : (∑ x ∈ s, (1 : X → ℚ) x) = M := by simp [hc,M]
  simp only [all3,formula,majority,mixed,pairs,sum_add_distrib,sum_sub_distrib,← mul_sum]
  have h := factor (X:=X) s
  unfold all3 at h
  simp only [h,Pi.sub_apply,Pi.add_apply,sum_add_distrib,sum_sub_distrib,hm]
  unfold localScore f M
  ring

variable {I : Type} [DecidableEq I] (s : Finset X) (hit : X → Finset I)

def mark (i : I) (x : X) : ℚ := if i ∈ hit x then 1 else 0

theorem sum_mark (i : I) : (∑ x ∈ s, mark hit i x) = (CodeJohnson.weight s hit i : ℚ) := by
  simp [CodeJohnson.weight,mark]

theorem lower (hc : s.card = 220000) (i j : I) (p : X → X → X → ℚ)
    (hp : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s,
      formula (mark hit i) (mark hit j) (mark hit i * mark hit j) x y z ≤ p x y z) :
    ∃ v : ℚ, let a := fraction s hit i
             let b := fraction s hit j
             v ≤ (a+b)/2 ∧ 0 ≤ 1-a-b+v ∧ 0 ≤ v ∧ M^3 * localScore a b v ≤ all3 s p := by
  let l := mark hit i
  let r := mark hit j
  let v := l*r
  have he (x : X) : 2*v x ≤ l x+r x ∧ l x+r x ≤ 1+v x ∧ 0 ≤ v x := by
    dsimp [v,l,r,mark]
    split_ifs <;> norm_num
  have h₁ := sum_le_sum (s:=s) fun x _ => (he x).1
  have h₂ := sum_le_sum (s:=s) fun x _ => (he x).2.1
  have h₃ := sum_nonneg (s:=s) fun x _ => (he x).2.2
  rw [← mul_sum,sum_add_distrib] at h₁
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,hc,mul_one,show ((220000:ℕ):ℚ) = 220000 by decide +kernel] at h₂
  refine ⟨(∑ x ∈ s, v x)/M,?_⟩
  have ha : fraction s hit i = (∑ x ∈ s, l x)/M := by rw [fraction,← sum_mark]
  have hb : fraction s hit j = (∑ x ∈ s, r x)/M := by rw [fraction,← sum_mark]
  dsimp only
  rw [ha,hb,← count s hc]
  refine ⟨?_,?_,div_nonneg h₃ (by decide +kernel),?_⟩
  · unfold M; linarith
  · unfold M; linarith
  · exact sum_le_sum fun x hx => sum_le_sum fun y hy => sum_le_sum (hp x hx y hy)

end CST2.GoldMarks
#print axioms CST2.GoldMarks.factor
#print axioms CST2.GoldMarks.count
#print axioms CST2.GoldMarks.sum_mark
#print axioms CST2.GoldMarks.lower
