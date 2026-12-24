import WireTensor
import Mathlib.Logic.Equiv.Fin.Basic

/-! Explicit high-bit-first order for the 16 blocks of 1024 entries.
Each block uses six consecutive rows. The digit folded before the
splice is the low digit of a polynomial exponent. -/
noncomputable section
open CST2.Tensor Finset Polynomial
open scoped Classical
namespace RationalSwitch.Wire
set_option maxHeartbeats 1700000
set_option maxRecDepth 6000

def splitBits (m : ℕ) : (n : ℕ) → Word Bool (m+n) → Word Bool n × Word Bool m
  | 0, v => ((), v)
  | n+1, v =>
    let p := splitBits m n v.2
    ((v.1, p.1), p.2)

def joinEquiv (m n : ℕ) : Word Bool n × Word Bool m ≃ Word Bool (m+n) where
  toFun p := joinBits Bool m n p.1 p.2
  invFun := splitBits m n
  left_inv := by
    rintro ⟨x,y⟩
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [joinBits, splitBits, ih]
      rfl
  right_inv := by
    intro z
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [joinBits, splitBits, ih]
      rfl

/-- The first bit selects the lower or upper half. -/
def binary : (n : ℕ) → Fin (2^n) ≃ Word Bool n
  | 0 => finOneEquiv
  | n+1 => ((finCongr (pow_succ' 2 n)).trans finProdFinEquiv.symm).trans
      (finTwoEquiv.prodCongr (binary n))

def number (n : ℕ) (x : Word Bool n) : ℕ := ((binary n).symm x).val

theorem number_binary (n : ℕ) (x : Fin (2^n)) : number n (binary n x) = x.val := by
  rw [number, Equiv.symm_apply_apply]

theorem number_succ (n : ℕ) (x : Word Bool (n+1)) :
    number (n+1) x = number n x.2 + 2^n * (finTwoEquiv.symm x.1).val := by
  rw [number, binary]
  rfl

theorem number_join (m n : ℕ) (x : Word Bool n) (y : Word Bool m) :
    number (m+n) (joinBits Bool m n x y) = 2^m * number n x + number m y := by
  induction n with
  | zero =>
    have hz : number 0 x = 0 := rfl
    rw [hz, joinBits, mul_zero, zero_add]
    rfl
  | succ n ih =>
    rw [joinBits]
    change number (m+n+1) (x.1, joinBits Bool m n x.2 y) = _
    rw [number_succ (m+n) (x.1, joinBits Bool m n x.2 y), number_succ n x]
    change number (m+n) (joinBits Bool m n x.2 y) +
      2^(m+n) * (finTwoEquiv.symm x.1).val = _
    rw [ih, pow_add]
    ring

def limbOrder : Fin 16 × Fin 6 ≃ Fin 96 := finProdFinEquiv

theorem limb_val (a : Fin 16) (b : Fin 6) :
    (limbOrder (a,b)).val = 6 * a.val + b.val := Nat.add_comm _ _

variable {K : Type} (basis : Fin 6 → K)

def canonicalLayout : Layout K where
  block i := binary 4 (limbOrder.symm i).1
  basis i := basis (limbOrder.symm i).2
  digit := binary 5
  order := ((Equiv.refl (Word Bool 9)).prodCongr (binary 5)).trans (joinEquiv 5 9)

def blockBits (a : Fin 16) (u : Fin 32) :=
  joinBits Bool 5 4 (binary 4 a) (binary 5 u)

theorem canonical_bucket (a : Fin 16) (b : Fin 6) (u : Fin 32) :
    bucket (canonicalLayout basis) (limbOrder (a,b)) u = blockBits a u := by
  simp only [bucket, canonicalLayout, blockBits, Equiv.symm_apply_apply]

theorem canonical_basis (a : Fin 16) (b : Fin 6) :
    (canonicalLayout basis).basis (limbOrder (a,b)) = basis b := by
  simp only [canonicalLayout, Equiv.symm_apply_apply]

theorem canonical_index (a : Fin 16) (u v : Fin 32) :
    number 14 ((canonicalLayout basis).order (blockBits a u, v)) =
      1024 * a.val + 32 * u.val + v.val := by
  change number (5+9) (joinBits Bool 5 9
    (joinBits Bool 5 4 (binary 4 a) (binary 5 u)) (binary 5 v)) = _
  rw [number_join]
  change 2^5 * number (5+4) (joinBits Bool 5 4 (binary 4 a) (binary 5 u)) +
    number 5 (binary 5 v) = _
  rw [number_join, number_binary, number_binary, number_binary]
  ring

theorem blockBits_inj {a a' : Fin 16} {u u' : Fin 32}
    (h : blockBits a u = blockBits a' u') : a = a' ∧ u = u' := by
  have hp : (binary 4 a, binary 5 u) = (binary 4 a', binary 5 u') :=
    (joinEquiv 5 4).injective h
  exact ⟨(binary 4).injective (congrArg Prod.fst hp),
    (binary 5).injective (congrArg Prod.snd hp)⟩

variable {B : Type} [Field B] [Field K] [Algebra B K] {c : Bool}

/-- Reassembly of the six coefficients for one symbol, with exponent
`u + 32*v` and polynomial row `6*a + b`. -/
theorem canonical_input (f : First B c) (a : Fin 16) (u v : Fin 32) :
    input (canonicalLayout basis) f (blockBits a u, v) =
      ∑ b, basis b * (((f.solve.P (limbOrder (a,b))).map (algebraMap B K)) /ₘ
        (f.solve.D.map (algebraMap B K))).coeff (u.val + 32 * v.val) := by
  rw [input, sum_eq_single u]
  · rw [← limbOrder.sum_comp, Fintype.sum_prod_type, sum_eq_single a]
    · apply sum_congr rfl
      intro b _
      rw [canonical_bucket, canonical_basis, ite_eq_left rfl, Nat.add_comm u.val, Nat.mul_comm 32]
    · intro i _ hi
      apply sum_eq_zero
      intro b _
      rw [canonical_bucket, ite_eq_right (fun h => hi (blockBits_inj h).1.symm)]
    · simp
  · intro j _ hj
    rw [← limbOrder.sum_comp]
    apply sum_eq_zero
    rintro ⟨i,b⟩ _
    rw [canonical_bucket, ite_eq_right (fun h => hj (blockBits_inj h).2.symm)]
  · simp

end RationalSwitch.Wire
