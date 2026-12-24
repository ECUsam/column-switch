import WireFold
import WireTail

/-! The transpose is used in both directions. The first nine high bits
are four block bits and five residue bits. The 32 remaining coefficients
are kept in low-to-high order throughout the splice. -/
noncomputable section
open Finset CST2.Tensor ColumnSwitch Polynomial
open scoped Classical
namespace RationalSwitch.Wire
open Compose Numeric
set_option maxHeartbeats 1600000
set_option maxRecDepth 4200
variable {B K R : Type} [Field B] [Field K] [Algebra B K] {n : ℕ} {c : Bool}

def challenges : {n : ℕ} → Rounds K n → Word K n
  | 0, _ => ()
  | _+1, u => ((u 0).z, challenges (next u))

theorem folded (s : State K R n) (u : Rounds K n) (r : R) :
    (finish s u).x ((),r) =
      ∑ i, chi n (challenges u) i * s.x (i,r) := by
  induction n with
  | zero =>
    change s.x ((),r) = ∑ i : Unit, (1:K) * s.x (i,r)
    simp
  | succ n ih =>
    rw [finish, ih]
    change _ = ∑ i : Bool × Word Bool n,
      chi (n+1) ((u 0).z, challenges (next u)) i * s.x (i,r)
    rw [Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    simp only [advance, data, line, splitVec, chi, ite_true, Bool.false_eq_true, ite_false]
    ring

def joinBits (A : Type) (m : ℕ) : (n : ℕ) → Word A n → Word A m → Word A (m+n)
  | 0, _, v => v
  | n+1, a, v => (a.1, joinBits A m n a.2 v)

def frontBits (x : Word K 9) : Word K 4 := (x.1, x.2.1, x.2.2.1, x.2.2.2.1, ())
def backBits (x : Word K 9) : Word K 5 := x.2.2.2.2

theorem chi_split (a : Word Bool 4) (b : Word Bool 5) (z : Word K 9) :
    chi 9 z (joinBits Bool 5 4 a b) =
      chi 4 (frontBits z) a * chi 5 (backBits z) b := by
  simp only [joinBits, chi, frontBits, backBits, mul_one, mul_assoc]
  rfl

/-- A fixed choice of row and limb ordering. The maps are parameters
of the encoding and do not depend on the sampled positions. -/
structure Layout (K : Type) where
  block : Fin 96 → Word Bool 4
  basis : Fin 96 → K
  digit : Fin 32 ≃ Word Bool 5
  order : Rows (Fin 32) 9 ≃ Word Bool 14

variable (e : Layout K)

def bucket (i : Fin 96) (u : Fin 32) := joinBits Bool 5 4 (e.block i) (e.digit u)

def input (f : First B c) (j : Rows (Fin 32) 9) : K :=
  ∑ u : Fin 32, ∑ i : Fin 96, if j.1 = bucket e i u then
    e.basis i * (((f.solve.P i).map (algebraMap B K)) /ₘ
      (f.solve.D.map (algebraMap B K))).coeff (j.2.val * 32 + u.val) else 0

def pre (f : First B c) (u : Rounds K 9) (h : K[X]) (low : h.natDegree < 32) :
    BeforeLink B K c :=
  ⟨f, h, low, fun i => chi 4 (frontBits (challenges u)) (e.block i) * e.basis i,
    fun v => chi 5 (backBits (challenges u)) (e.digit v)⟩

theorem transpose (f : First B c) (u : Rounds K 9) (h : K[X]) (low : h.natDegree < 32)
    (s : State K (Fin 32) 9) (hs : s.x = input e f) (r : Fin 32) :
    (finish s u).x ((),r) = (pre e f u h low).output r := by
  rw [folded, hs]
  unfold BeforeLink.output ColumnSwitch.Tail.direct
  simp only [input, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single (bucket e i v)]
  · simp only [ite_true, pre, BeforeLink.readout, bucket, chi_split]
    ring
  · intro j _ hj
    simp [hj]
  · simp

end RationalSwitch.Wire
