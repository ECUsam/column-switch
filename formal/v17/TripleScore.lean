import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Appendix E.3. Count ordered triples, without replacement.
The three pair indicators overcount an all-hit coordinate once.
Subtracting that indicator gives the integer polynomial f. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.TripleScore
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

def f (L v : ℤ) := v * (v-1) * (3*L-4-v)

variable {X A : Type} [Fintype X]

def bit (s : Finset X) (i : X) : ℤ := if i ∈ s then 1 else 0

omit [Fintype X] in
theorem bit_bounds (s : Finset X) (i : X) : 0 ≤ bit s i ∧ bit s i ≤ 1 := by
  unfold bit
  split <;> omega

theorem mass (s : Finset X) : ∑ i, bit s i = (s.card : ℤ) := by
  rw [show (∑ i, bit s i) = ∑ _i ∈ univ.filter (fun i => i ∈ s), (1 : ℤ) by
    rw [sum_filter]; rfl]
  simp

/-- This expression is the number of symbols lost after deduplication. -/
def score (a b c : A) : ℤ :=
  (if a=b then 1 else 0) + (if b=c then 1 else 0) + (if c=a then 1 else 0) -
    (if a=b ∧ b=c then 1 else 0)

theorem distinct_symbols (a b c : A) :
    score a b c = 3 - (({a,b,c} : Finset A).card:ℤ) := by
  by_cases h : a=b
  · subst b
    by_cases k : a=c
    · subst c; simp [score]
    · simp [score,k,Ne.symm k]
  by_cases k : b=c
  · subst c; simp [score,h,Ne.symm h]
  by_cases l : a=c
  · subst c; simp [score,h,k]
  simp [score,h,k,l,Ne.symm l]

def two (s : Finset X) (x y _ : X) := bit s x * bit s y
def three (s : Finset X) (x y z : X) := bit s x * bit s y * bit s z

omit [Fintype X] in
theorem local_bound (s : Finset X) (v : X → A)
    (agree : ∀ x ∈ s, ∀ y ∈ s, v x = v y) (x y z : X) :
    two s x y z + two s y z x + two s z x y - three s x y z ≤ score (v x) (v y) (v z) := by
  have a := agree x
  have b := agree y
  have c := agree z
  by_cases hx : x ∈ s <;> by_cases hy : y ∈ s <;> by_cases hz : z ∈ s <;>
    simp only [two,three,bit,hx,hy,hz,ite_true,ite_false,score] <;>
    split_ifs <;> first | omega | grind

/-- The ordering of the three positions does not privilege one pair. -/
def ordered (g : X → X → X → ℤ) : ℤ :=
  ∑ x, ∑ y ∈ univ.erase x, ∑ z ∈ (univ.erase x).erase y, g x y z

theorem unroll (g : X → X → X → ℤ) :
    ordered g = ∑ x, ∑ y, ∑ z, if y ≠ x ∧ z ≠ y ∧ z ≠ x then g x y z else 0 := by
  unfold ordered
  apply sum_congr rfl
  intro x _
  rw [show univ.erase x = univ.filter (fun y => y ≠ x) by ext; simp, sum_filter]
  apply sum_congr rfl
  intro y _
  by_cases h : y = x
  · simp [h]
  rw [ite_eq_left h,show (univ.filter fun z => z ≠ x).erase y =
      univ.filter (fun z => z ≠ y ∧ z ≠ x) by ext; simp, sum_filter]
  simp [h]

theorem rotate (g : X → X → X → ℤ) :
    ordered (fun x y z => g y z x) = ordered g := by
  rw [unroll,unroll,sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro x _
  have he : (y ≠ x ∧ z ≠ y ∧ z ≠ x) ↔ (z ≠ y ∧ x ≠ z ∧ x ≠ y) := by grind
  simp only [he]

theorem pairs (s : Finset X) (c : ℤ) :
    (∑ x, ∑ y ∈ univ.erase x, bit s x * bit s y * c) =
      (s.card : ℤ)*(s.card-1)*c := by
  have h (x : X) : (∑ y ∈ univ.erase x, bit s x * bit s y * c) =
      bit s x * ((s.card:ℤ)-1) * c := by
    rw [← sum_mul,← mul_sum,sum_erase_eq_sub (mem_univ x),mass]
    by_cases hx : x ∈ s <;> simp [bit,hx]
  simp only [h,← sum_mul,mass]

theorem two_sum (s : Finset X) :
    ordered (two s) = (s.card:ℤ)*(s.card-1)*((Fintype.card X:ℤ)-2) := by
  rw [ordered,← pairs s]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y hy
  unfold two
  rw [sum_const,nsmul_eq_mul,mul_comm, card_erase_of_mem hy]
  have hh : 0 < (univ.erase x).card := card_pos.mpr ⟨y,hy⟩
  have hp : 0 < (univ : Finset X).card := card_pos.mpr ⟨x,mem_univ _⟩
  rw [Nat.cast_sub hh,card_erase_of_mem (mem_univ x),Nat.cast_sub hp,card_univ]
  ring

theorem three_sum (s : Finset X) :
    ordered (three s) = (s.card:ℤ)*(s.card-1)*(s.card-2) := by
  rw [ordered,← pairs s]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y hy
  unfold three
  rw [← mul_sum,sum_erase_eq_sub hy,sum_erase_eq_sub (mem_univ x),mass]
  by_cases hx : x ∈ s <;> by_cases h : y ∈ s <;> simp [bit,hx,h]
  ring

theorem coordinate (s : Finset X) (v : X → A)
    (agree : ∀ x ∈ s, ∀ y ∈ s, v x = v y) :
    f (Fintype.card X) s.card ≤ ordered (fun x y z => score (v x) (v y) (v z)) := by
  have h : f (Fintype.card X) s.card =
      ordered (two s) + ordered (fun x y z => two s y z x) +
      ordered (fun x y z => two s z x y) - ordered (three s) := by
    rw [rotate (fun x y z => two s y z x),rotate (two s),two_sum,three_sum,f]
    ring
  rw [h]
  simp only [ordered,← sum_add_distrib,← sum_sub_distrib]
  exact sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ => local_bound s v agree x y z

end CST2.TripleScore
#print axioms CST2.TripleScore.bit_bounds
#print axioms CST2.TripleScore.mass
#print axioms CST2.TripleScore.distinct_symbols
#print axioms CST2.TripleScore.local_bound
#print axioms CST2.TripleScore.unroll
#print axioms CST2.TripleScore.rotate
#print axioms CST2.TripleScore.pairs
#print axioms CST2.TripleScore.two_sum
#print axioms CST2.TripleScore.three_sum
#print axioms CST2.TripleScore.coordinate
