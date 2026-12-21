import TripleScore

/-! Integer convexity and the lower half of (16). The supporting
line has nonnegative slope, so a row may keep more than T hits. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.TripleBalance
open TripleScore
set_option maxHeartbeats 2300000
set_option maxRecDepth 6600

def slope (L a : ℤ) := f L (a+1) - f L a

theorem second_difference (L v : ℤ) :
    f L v - 2*f L (v-1) + f L (v-2) = 6*(L-v) := by
  unfold f
  ring

theorem support {L v a : ℤ} (ha : a < L) (hv : v ≤ L) :
    f L a + (v-a)*slope L a ≤ f L v := by
  have h : f L v - (f L a + (v-a)*slope L a) =
      (v-a)*(v-a-1)*(3*L-4-2*a-v) := by unfold slope f; ring
  rw [← sub_nonneg,h]
  by_cases e : v = a ∨ v = a+1
  · rcases e with rfl | rfl <;> ring_nf <;> omega
  have hp : 0 ≤ (v-a)*(v-a-1) := by
    by_cases h' : v ≤ a
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  exact mul_nonneg hp (by omega)

def lower (L n a w : ℤ) := (n-w)*f L a + w*f L (a+1)

variable {X J A : Type} [Fintype J]

theorem balance (v : J → ℤ) {L a w : ℤ} (hL : 3 ≤ L) (ha : 0 ≤ a) (hlt : a < L)
    (hv : ∀ j, v j ≤ L) (hs : a*Fintype.card J + w ≤ ∑ j, v j) :
    lower L (Fintype.card J) a w ≤ ∑ j, f L (v j) := by
  have hn : 0 ≤ slope L a := by
    rw [show slope L a = 3*a*(2*L-3-a) by unfold slope f; ring]
    exact mul_nonneg (mul_nonneg (by decide) ha) (by omega)
  have h := sum_le_sum (s:=univ) fun j _ => support hlt (hv j)
  refine le_trans ?_ h
  rw [sum_add_distrib,← sum_mul,sum_sub_distrib,sum_const,sum_const,
    card_univ,nsmul_eq_mul,nsmul_eq_mul]
  have hc := mul_le_mul_of_nonneg_right hs hn
  unfold lower
  unfold slope at hc ⊢
  linarith

variable [Fintype X]

def slice (hit : X → Finset J) (j : J) : Finset X := univ.filter fun x => j ∈ hit x

def total (word : X → J → A) (x y z : X) :=
  ∑ j, score (word x j) (word y j) (word z j)

theorem counted (hit : X → Finset J) :
    ∑ j, ((slice hit j).card:ℤ) = ∑ x, ((hit x).card:ℤ) := by
  simp only [← mass]
  rw [sum_comm]
  simp [bit,slice]

theorem exchange (word : X → J → A) :
    ordered (total word) =
      ∑ j, ordered (fun x y z => score (word x j) (word y j) (word z j)) := by
  unfold ordered total
  symm
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]

def consistent (hit : X → Finset J) (word : X → J → A) :=
  ∀ x y j, j ∈ hit x → j ∈ hit y → word x j = word y j

theorem lower_bound (hit : X → Finset J) (word : X → J → A)
    {T a w : ℕ} (hh : ∀ x, T ≤ (hit x).card) (hc : consistent hit word)
    (hL : 3 ≤ Fintype.card X) (ha : a < Fintype.card X)
    (hw : Fintype.card X * T = a * Fintype.card J + w) :
    lower (Fintype.card X) (Fintype.card J) a w ≤ ordered (total word) := by
  have hsum : (a:ℤ)*Fintype.card J + w ≤ ∑ j, ((slice hit j).card:ℤ) := by
    rw [counted]
    have h := sum_le_sum (s:=univ) fun x _ => (show (T:ℤ) ≤ (hit x).card from Nat.cast_le.mpr (hh x))
    rw [sum_const,card_univ,nsmul_eq_mul] at h
    convert h using 1
    exact_mod_cast hw.symm
  rw [exchange]
  refine le_trans (balance _ (by exact_mod_cast hL) (Nat.cast_nonneg a)
    (Nat.cast_lt.mpr ha) (fun j => Nat.cast_le.mpr (card_le_univ _)) hsum) ?_
  apply sum_le_sum
  intro j _
  exact coordinate _ (fun x => word x j)
    (fun x hx y hy => hc x y j (mem_filter.mp hx).2 (mem_filter.mp hy).2)

end CST2.TripleBalance
#print axioms CST2.TripleBalance.second_difference
#print axioms CST2.TripleBalance.support
#print axioms CST2.TripleBalance.balance
#print axioms CST2.TripleBalance.counted
#print axioms CST2.TripleBalance.exchange
#print axioms CST2.TripleBalance.lower_bound
