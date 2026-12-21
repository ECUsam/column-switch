import GoldGap

/-! Average on ordered draws with replacement. The three cells with
one repeated pair and the full diagonal have separate prices. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.GoldTriple
open GoldGap
set_option maxHeartbeats 2300000

variable {X I : Type}

def all3 (s : Finset X) (p : X → X → X → ℚ) :=
  ∑ x ∈ s, ∑ y ∈ s, ∑ z ∈ s, p x y z

def price (x y z : X) :=
  if x=y then (if y=z then D else rep) else
    if z=x then rep else if z=y then rep else U

theorem one (s : Finset X) (w : X) (hw : w ∈ s) (p q : ℚ) :
    (∑ z ∈ s, if z=w then p else q) = p+((s.card:ℚ)-1)*q := by
  rw [← add_sum_erase s _ hw,ite_eq_left rfl]
  congr 1
  have h : 0 < s.card := card_pos.mpr ⟨w,hw⟩
  rw [sum_congr rfl (show ∀ z ∈ s.erase w, (if z=w then p else q) = q from
    fun _ hz => ite_eq_right (mem_erase.mp hz).1)]
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem hw,Nat.cast_sub h,Nat.cast_one]

theorem row (s : Finset X) (x : X) (hx : x ∈ s) (y : X) (hy : y ∈ s) :
    (∑ z ∈ s, price x y z) =
      if y=x then D+((s.card:ℚ)-1)*rep else 2*rep+((s.card:ℚ)-2)*U := by
  by_cases e : x=y
  · subst y
    simpa [price,eq_comm] using one s x hx D rep
  rw [ite_eq_right (Ne.symm e),← add_sum_erase s _ hx]
  have h : 0 < s.card := card_pos.mpr ⟨x,hx⟩
  have he (z : X) (hz : z ∈ s.erase x) :
      price x y z = (if z=y then rep else U) := by simp [price,e,(mem_erase.mp hz).1]
  rw [sum_congr rfl he,one (s.erase x) y (mem_erase.mpr ⟨Ne.symm e,hy⟩),
    card_erase_of_mem hx,Nat.cast_sub h,Nat.cast_one]
  simp [price,e]
  ring

theorem price_sum (s : Finset X) (hc : s.card = 220000) :
    all3 s price = M^3*high := by
  have h (x : X) (hx : x ∈ s) : (∑ y ∈ s, ∑ z ∈ s, price x y z) =
      D+((s.card:ℚ)-1)*rep+((s.card:ℚ)-1)*(2*rep+((s.card:ℚ)-2)*U) := by
    rw [sum_congr rfl (row s x hx),one s x hx]
  rw [all3,sum_congr rfl h,sum_const,nsmul_eq_mul,hc]
  norm_num
  decide +kernel

variable [Fintype I]

theorem upper (s : Finset X) (hc : s.card = 220000)
    (p : I → X → X → X → ℚ)
    (hp : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, ∑ i, p i x y z ≤ n * price x y z) :
    ∑ i, all3 s (p i) ≤ n * (M^3 * high) := by
  rw [← price_sum s hc]
  unfold all3
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun x hx => ?_
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun y hy => ?_
  rw [sum_comm,mul_sum]
  exact sum_le_sum (hp x hx y hy)

end CST2.GoldTriple
#print axioms CST2.GoldTriple.one
#print axioms CST2.GoldTriple.row
#print axioms CST2.GoldTriple.price_sum
#print axioms CST2.GoldTriple.upper
