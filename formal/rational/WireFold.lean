import ComposeTruth
import Tensor

/-! The actual high-bit-first quadratic transcript. Neither a round
implication nor a polynomial coincidence is stored in this datatype. -/
noncomputable section
open CST2.Tensor Finset ColumnSwitch
namespace RationalSwitch.Wire
open Compose
set_option maxHeartbeats 1200000
variable {K R : Type} [Field K] {n : ℕ}

abbrev Rows (R : Type) (n : ℕ) := Word Bool n × R

structure State (K R : Type) (n : ℕ) where
  w : Rows R n → K
  x : Rows R n → K
  v : K

structure Msg (K : Type) where
  a : K
  b : K
  z : K

abbrev Rounds (K : Type) (n : ℕ) := Fin n → Msg K

def splitVec (b : Bool) (w : Rows R (n+1) → K) (i : Rows R n) := w ((b, i.1), i.2)

def data (s : State K R (n+1)) (m : Msg K) : RoundData K (Rows R n) :=
  ⟨splitVec false s.w, splitVec true s.w, splitVec false s.x, splitVec true s.x,
    s.v, m.a, m.b⟩

def advance (s : State K R (n+1)) (m : Msg K) : State K R n :=
  let d := data s m
  ⟨line d.w₀ d.w₁ m.z, line d.x₀ d.x₁ m.z, (reply d.parent d.a d.b).eval m.z⟩

def next (u : Rounds K (n+1)) : Rounds K n := fun j => u j.succ

def rest (n j : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) id
    (fun _ g k => Nat.casesOn (motive := fun _ => ℕ) k 0 g) j n

def walk : {n : ℕ} → State K R n → Rounds K n → (j : ℕ) → State K R (rest n j)
  | _, s, _, 0 => s
  | 0, s, _, _+1 => s
  | _+1, s, u, j+1 => walk (advance s (u 0)) (next u) j

def finish : {n : ℕ} → State K R n → Rounds K n → State K R 0
  | 0, s, _ => s
  | _+1, s, u => finish (advance s (u 0)) (next u)

def packet : {n : ℕ} → State K R n → Rounds K n →
    (j : Fin n) → RoundData K (Rows R (rest n (j.val + 1)))
  | 0, _, _, j => Fin.elim0 j
  | n+1, s, u, j =>
    Fin.cases (motive := fun i => RoundData K (Rows R (rest (n+1) (i.val + 1))))
      (data s (u 0)) (fun i => packet (advance s (u 0)) (next u) i) j

variable [Fintype R]

def truth (s : State K R n) := s.v = dot s.w s.x

def claim (s : State K R n) (u : Rounds K n) (j : ℕ) := truth (walk s u j)

theorem bisect (s : State K R (n+1)) (m : Msg K) :
    truth s ↔
      (data s m).parent = dot (data s m).w₀ (data s m).x₀ +
        dot (data s m).w₁ (data s m).x₁ := by
  change (s.v = ∑ j : (Bool × Word Bool n) × R, s.w j * s.x j) ↔ _
  simp only [dot, data, splitVec, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [add_comm]
  rfl

theorem edges (s : State K R n) (u : Rounds K n) (j : Fin n) :
    let d := packet s u j
    let z := (u j).z
    (claim s u j.val ↔ d.parent = dot d.w₀ d.x₀ + dot d.w₁ d.x₁) ∧
    (claim s u (j.val+1) ↔ (reply d.parent d.a d.b).eval z =
      dot (line d.w₀ d.w₁ z) (line d.x₀ d.x₁ z)) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    cases j using Fin.cases with
    | zero =>
      simp only [packet, Fin.val_zero, claim, walk]
      exact ⟨bisect s (u 0), Iff.rfl⟩
    | succ i =>
      simp only [packet, Fin.val_succ, claim, walk]
      exact ih _ (next u) i

theorem finish_true (s : State K R n) (u : Rounds K n) :
    claim s u n ↔ truth (finish s u) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [claim, walk, finish]
    exact ih _ _

theorem begin_true (s : State K R n) (u : Rounds K n) :
    claim s u 0 ↔ truth s := by
  simp only [claim, walk]
  rfl

theorem end_product (s : State K Unit 0) : truth s ↔ s.v = s.w ((),()) * s.x ((),()) := by
  change (s.v = ∑ j : Unit × Unit, s.w j * s.x j) ↔ _
  rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_unique]
  rfl

end RationalSwitch.Wire
