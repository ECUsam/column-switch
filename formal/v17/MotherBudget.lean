/-! Exact two-anchor head costs for the three external list caps.
All comparisons use natural cross products with positive denominators.
The check imports neither a list theorem nor an oracle model. In
particular a large estimate for m = n+1 is not a probability lower bound. -/
namespace CST2.MotherBudget

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

structure Head where
  n : Nat
  T : Nat
  L : Nat
  a : Nat
  b : Nat

def dkt8 : Head := ⟨262144,84411,16083584988690,4,15⟩
def dkt4 : Head := ⟨131072,61866,15917302163920,4,15⟩
def hybrid : Head := ⟨65536,30920,8999889007802,5,14⟩

def q (p : Nat) := p^2
def Q (p : Nat) := (q p)^3
def c (p : Nat) (h : Head) := q p - (h.n - h.T)

/-- With sigma = c/q, J = floor(L/sigma) but A = Lq/sigma
is never rounded. Its numerator over c is q^2 L. -/
def J (p : Nat) (h : Head) := q p * h.L / c p h
def Araw (p : Nat) (h : Head) := (q p)^2 * h.L

def tripleFactor (p : Nat) (h : Head) (m : Nat) :=
  (c p h)^3 * m * (m-1) * (m-h.n)

def tripleNum (p : Nat) (h : Head) (b : Nat) := b^2 * (Araw p h)^3
def tripleDen (p : Nat) (h : Head) (m : Nat) :=
  (Q p)^2 * tripleFactor p h m

/-- Add d^2 binom(J,2)/Q^2 to the triple term. Doubling the
denominator avoids all division in the pair count. -/
def anchorNum (p : Nat) (h : Head) (m d b : Nat) :=
  d^2 * J p h * (J p h - 1) * tripleFactor p h m + 2 * tripleNum p h b

def anchorDen (p : Nat) (h : Head) (m : Nat) := 2 * tripleDen p h m

/-- The three summands are (2J+m)/Q, Lq/(cq^4), and 2A/Q^2.
Keep the literal common denominator, even though Q = q^3. -/
def projNum (p : Nat) (h : Head) (m : Nat) :=
  (2 * J p h + m) * Q p * c p h * (q p)^4 +
  h.L * q p * (Q p)^2 + 2 * Araw p h * (q p)^4

def projDen (p : Nat) (h : Head) := (Q p)^2 * c p h * (q p)^4

/-- The two upper bounds use 36/10^13 and 170/10^6 after scaling
by 2^128. Check both the dimensions in the text and the conservative
degree pair (20,15) used by hybrid3_gear.py. With the smaller cutoff,
even the triple summand at the actual degree exceeds 49 times 10^12. -/
def Checks (p : Nat) (h : Head) : Prop :=
  let m := 2^40
  let small := h.n + 1
  0 < h.T ∧ h.T < h.n ∧ h.n < m ∧ 0 < c p h ∧
  J p h = h.L ∧
  0 < anchorDen p h m ∧ 0 < projDen p h ∧ 0 < tripleDen p h small ∧
  10^13 * 2^128 * anchorNum p h m (h.a+h.b) h.b < 36 * anchorDen p h m ∧
  10^13 * 2^128 * anchorNum p h m 20 15 < 36 * anchorDen p h m ∧
  10^6 * 2^128 * projNum p h m < 170 * projDen p h ∧
  49 * 10^12 * tripleDen p h small < 2^128 * tripleNum p h h.b ∧
  49 * 10^12 * anchorDen p h small < 2^128 * anchorNum p h small (h.a+h.b) h.b ∧
  49 * 10^12 * anchorDen p h small < 2^128 * anchorNum p h small 20 15

theorem baby_dkt8 : Checks 2013265921 dkt8 := by
  unfold Checks
  decide +kernel

theorem baby_dkt4 : Checks 2013265921 dkt4 := by
  unfold Checks
  decide +kernel

theorem baby_hybrid : Checks 2013265921 hybrid := by
  unfold Checks
  decide +kernel

theorem koala_dkt8 : Checks 2130706433 dkt8 := by
  unfold Checks
  decide +kernel

theorem koala_dkt4 : Checks 2130706433 dkt4 := by
  unfold Checks
  decide +kernel

theorem koala_hybrid : Checks 2130706433 hybrid := by
  unfold Checks
  decide +kernel

theorem all_six (p : Nat) (h : Head) (field : p = 2013265921 ∨ p = 2130706433)
    (head : h = dkt8 ∨ h = dkt4 ∨ h = hybrid) : Checks p h := by
  rcases field with rfl | rfl <;> rcases head with rfl | rfl | rfl
  · exact baby_dkt8
  · exact baby_dkt4
  · exact baby_hybrid
  · exact koala_dkt8
  · exact koala_dkt4
  · exact koala_hybrid

end CST2.MotherBudget
#print axioms CST2.MotherBudget.baby_dkt8
#print axioms CST2.MotherBudget.baby_dkt4
#print axioms CST2.MotherBudget.baby_hybrid
#print axioms CST2.MotherBudget.koala_dkt8
#print axioms CST2.MotherBudget.koala_dkt4
#print axioms CST2.MotherBudget.koala_hybrid
#print axioms CST2.MotherBudget.all_six
