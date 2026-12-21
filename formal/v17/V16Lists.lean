import TailInputs
import V16TailRow
import Mathlib.Tactic.Positivity

/-! Hybrid tail lists. We separate three setup events, quantified over
all centers and all exact-size witnesses before taking a candidate list.
Their probability estimates are not premises or conclusions here.
The deterministic conversion checks the numerical thresholds with rational
arithmetic, uses no plane phase, and transfers to every extension width. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.V16Lists
open TailLine TailGroup CodeProject CodeRank
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

/-- Cost of an entropy estimate. The last three integers are upper
bounds in units of 1/1024 for the logarithms of cm, e rn/(sW), n/δ. -/
structure Cost where
  n : ℕ
  s : ℕ
  x : ℕ
  b : ℕ
  m : ℕ
  c : ℚ
  u : ℕ
  v : ℕ
  w : ℕ

def ratio (e : Cost) (W : ℚ) : ℚ :=
  68 * (e.s+1:ℕ) * e.n / (25 * e.s * W)

def left (e : Cost) (u v : ℕ) : ℚ :=
  ((e.s:ℚ) - 5*u/(309*1024)) / (e.s+1:ℕ) - 5*v/(309*1024)

def right (e : Cost) (w : ℕ) : ℚ :=
  (e.x:ℚ) + (e.s:ℚ)*e.b*e.n/((e.s+1:ℕ)*(e.m:ℚ)) + 5*w/(309*1024*(e.s+1:ℕ))

/-- Rational form of the entropy input at the observed mean W. Every
upper rounding of the three logarithms is permitted. There is no list
threshold in this predicate. We use 309/5 below log₂ q and 68/25 above e. -/
def entropy (e : Cost) (W penalty : ℚ) : Prop :=
  ∀ u v w : ℕ, ((e.c * e.m)^1024 ≤ (2:ℚ)^u) →
    (ratio e W)^1024 ≤ (2:ℚ)^v →
    ((e.n:ℚ) * 2^160)^1024 ≤ (2:ℚ)^w →
    W * left e u v ≤ right e w + penalty

structure Gap (e : Cost) (T : ℕ) (B eps : ℚ) : Prop where
  positive : 0 < (25:ℚ)*e.s*T
  first : (e.c * e.m)^1024 ≤ (2:ℚ)^e.u
  second : (ratio e T)^1024 ≤ (2:ℚ)^e.v
  third : ((e.n:ℚ)*2^160)^1024 ≤ (2:ℚ)^e.w
  budget : 0 ≤ right e e.w + B
  epsilon : 0 < eps
  gap : right e e.w + B + eps < T * left e e.u e.v

theorem score {X : Type} {S : Finset X} {f : X → ℕ} {e : Cost} {T : ℕ}
    {B eps penalty : ℚ} (h : Gap e T B eps)
    (he : entropy e (TailScore.mean S f) penalty) (hp : penalty ≤ B) :
    TailScore.check S f T := by
  refine ⟨fun W => if (T:ℚ) ≤ W then left e e.u e.v else 0, right e e.w + B,
    h.budget, ?_, ?_, ?_⟩
  · intro W hw
    dsimp only
    rw [ite_eq_left (le_refl _),ite_eq_left hw]
  · dsimp only
    split
    · rename_i hw
      have hd := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (25:ℚ) * e.s)
      have ha : ratio e (TailScore.mean S f) ≤ ratio e T :=
        div_le_div_of_nonneg_left (by positivity) h.positive hd
      have hb : 0 ≤ ratio e (TailScore.mean S f) :=
        div_nonneg (by positivity) (h.positive.le.trans hd)
      exact (he e.u e.v e.w h.first ((pow_le_pow_left₀ hb ha 1024).trans h.second)
        h.third).trans (add_le_add_right hp _)
    · rw [mul_zero]
      exact h.budget
  · dsimp only
    rw [ite_eq_left (le_refl _)]
    exact (lt_add_of_pos_right _ h.epsilon).trans h.gap

structure Sheet where
  p : TailCluster.Params
  k : ℕ
  n : ℕ
  d : ℕ
  theta64 : ℕ
  z : ℕ
  t1000 : ℕ
  B : ℕ
  cMillion : ℕ
  remU : ℕ
  remV : ℕ
  lineU : ℕ
  lineV : ℕ
  logDelta : ℕ
  remGap : ℚ
  lineGap : ℚ

def one : Sheet :=
  ⟨⟨4608,2283,2048,6,64,16233,1,1,0,0,0,2426⟩,
   2048,32768,19,74,200,45,1136,1080315,11379,4976,12463,3540,179200,10366/10000,1252⟩

def two : Sheet :=
  ⟨⟨640,293,2800,6,160,2375,1,1,0,0,0,3754⟩,
   256,8192,15,72,33,30,202,1084938,11847,5844,13816,4332,177152,747/10000,222⟩

def lineCost (a : Sheet) : Cost :=
  ⟨a.n,1,2*a.k+(a.p.b-2),1,a.p.u,2*(a.p.b:ℚ)^2,a.lineU,a.lineV,a.logDelta⟩

def remCost (a : Sheet) : Cost :=
  ⟨a.n,2,a.k,a.p.b,a.p.m,a.cMillion/1000000,a.remU,a.remV,a.logDelta⟩

def beta (a : Sheet) : ℚ := (2-(a.theta64:ℚ)/64)/3

def rho (a : Sheet) : ℚ := ((a.k-1:ℕ):ℚ)/a.n

def rowUpper (a : Sheet) : ℚ :=
  1 + 2^((62*a.theta64+63)/64) * rho a ^ a.d +
    (a.d:ℚ)*2^62 * rho a ^ (a.d-1)

/-- H(j+1) - 1, so the last summand at J-1 is 1/J. -/
def harmonic : ℕ → ℚ
  | 0 => 0
  | j+1 => harmonic j + 1/((j:ℚ)+2)

def J (a : Sheet) := a.n/a.z + 1

def Bz (a : Sheet) : ℚ := (a.n:ℚ)/J a + (a.z:ℚ) * harmonic (J a - 1)

def indexBase (a : Sheet) : ℚ :=
  68*a.n*J a / (25*2*a.z:ℚ) * (rho a + (1-rho a)*(a.t1000/1000:ℚ))^a.d

structure Ready (a : Sheet) : Prop where
  table : TailTables.checked a.p
  noPlane : a.p.v = 1
  theta : 64 ≤ a.theta64 ∧ a.theta64 ≤ 128
  weight : 0 ≤ beta a
  coefficient : rowUpper a ≤ (remCost a).c
  collision : (2:ℚ)^62 * rho a ^ a.d ≤ 1
  truncation : 0 < a.z ∧ J a < a.p.m ∧ 0 < a.t1000 ∧ a.t1000 < 1000
  index : indexBase a ^ a.z ≤ (a.t1000/1000:ℚ)^a.k / 2^165
  projected : Bz a ≤ a.B
  line : Gap (lineCost a) a.p.U 0 a.lineGap
  remainder : Gap (remCost a) a.p.T (beta a * a.B) a.remGap

theorem first : Ready one := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · constructor <;> decide +kernel
  · decide +kernel
  · rw [Nat.choose_two_right]
    decide +kernel
  all_goals first | decide +kernel | (constructor <;> decide +kernel)

theorem second : Ready two := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · constructor <;> decide +kernel
  · decide +kernel
  · rw [Nat.choose_two_right]
    decide +kernel
  all_goals first | decide +kernel | (constructor <;> decide +kernel)

variable {F : Type} [Field F]

/-- The independent index projection before mixing. This keeps equality
of all sampled mother values distinct from equality after mixing. -/
def project {n d k : ℕ} (x : Fin n → F) (w : V16Tail.Tape F n d)
    (i : Fin n) (u : Fin k → F) (j : Fin d) : F :=
  MotherRoot.row (x ((w i).1 j)) u

variable {I M H : Type} [Fintype I]

def load (A : I → M → H) (R : Finset M) : ℚ :=
  ∑ i, ((R.sup fun x => (R.filter fun z => A i z = A i x).card : ℕ):ℚ)/R.card

def projected (a : Sheet) (A : I → M → H) : Prop :=
  ∀ R : Finset M, R.card = a.p.m → load A R ≤ Bz a

variable {N : Type} [Fintype N] [Fintype F]

/-- The quantifier ranges over all disjoint groups of six, including
groups whose members need not be close to the center. -/
def lines (a : Sheet) (D : I → N → F) : Prop :=
  ∀ (y : I → F) G, packing (collinear F) a.p.b (univ : Finset (N → F)) G →
    G.card = a.p.u →
    entropy (lineCost a)
      (TailScore.mean G fun g => (TailScore.touch (hits D (fun _ => True) y) g).card) 0

def remainder (a : Sheet) (D : I → N → F) (A : I → (N → F) → H) : Prop :=
  ∀ (y : I → F) (R : Finset (N → F)), R.card = a.p.m → sparse (collinear F) a.p.b R →
    entropy (remCost a) (TailScore.mean R fun u => (hits D (fun _ => True) y u).card)
      (beta a * load A R)

theorem inputs {a : Sheet} {D : I → N → F} {A : I → (N → F) → H}
    (ok : Ready a) (hA : projected a A) (hl : lines a D) (hr : remainder a D A)
    (y : I → F) :
    TailInputs.Inputs a.p (hits D (fun _ => True) y)
      (candidates D (fun _ => True) y a.p.T) (fun _ => False) := by
  constructor
  · intro G hg hu
    have hu' : packing (collinear F) a.p.b (univ : Finset (N → F)) G :=
      ⟨fun g hm => ⟨subset_univ _,(hg.1 g hm).2⟩,hg.2⟩
    exact score ok.line (hl y G hu' hu) le_rfl
  · rw [ite_eq_left ok.noPlane]
    exact fun _ h => h
  · intro R _ hm hs _
    exact score ok.remainder (hr y R hm hs)
      (mul_le_mul_of_nonneg_left ((hA R hm).trans ok.projected) ok.weight)

variable (K C : Type) [Field K] [Algebra F K] [Fintype K] [Fintype C]

theorem simultaneous {a : Sheet} {D : I → N → F} {A : I → (N → F) → H}
    (ok : Ready a) (hq : 2013265921^2 ≤ Fintype.card F) (hz : scalarZeros D a.p.Z)
    (hA : projected a A) (hl : lines a D) (hr : remainder a D A) :
    CodeSimultaneous.bounds D (C → K) a.p.Z a.p.T a.p.L :=
  TailInputs.simultaneous K C ok.table hq hz
    (fun y => ⟨_,inputs ok hA hl hr y⟩)

def good (a : Sheet) (x : Fin a.n → F) (w : V16Tail.Tape F a.n a.d) : Prop :=
  let D := V16Tail.matrix a.k x w
  let A := project (k:=a.k) x w
  scalarZeros D a.p.Z ∧ projected a A ∧ lines a D ∧ remainder a D A

theorem domains {q : ℕ} (h : q = 2013265921^2 ∨ q = 2130706433^2) :
    2013265921^2 ≤ q ∧ 2^309 < q^5 ∧ q < 2^62 := by
  rcases h with rfl|rfl <;> decide +kernel

theorem both (hq : Fintype.card F = 2013265921^2 ∨ Fintype.card F = 2130706433^2)
    {x : Fin 32768 → F} {y : Fin 8192 → F}
    {w : V16Tail.Tape F 32768 19} {v : V16Tail.Tape F 8192 15}
    (h₁ : good one x w) (h₂ : good two y v) :
    CodeSimultaneous.bounds (V16Tail.matrix 2048 x w) (C → K) 2283 4608 2426 ∧
    CodeSimultaneous.bounds (V16Tail.matrix 256 y v) (C → K) 293 640 3754 := by
  have q := (domains hq).1
  exact ⟨simultaneous K C first q h₁.1 h₁.2.1 h₁.2.2.1 h₁.2.2.2,
    simultaneous K C second q h₂.1 h₂.2.1 h₂.2.2.1 h₂.2.2.2⟩

end CST2.V16Lists
