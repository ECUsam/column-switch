import BlockChain
import BlockSeed

/-! Appendix D. Convert the exact integer comparison into the
probability test on the six-layer Block matrix. The denominator
contains q^(24576 + 8192 - 1024) after including the first-layer
q^(2*512) numerator. Keep every large power factored. -/
noncomputable section
namespace CST2.BlockTest
open PairBounds PairSlope
set_option maxHeartbeats 1200000
set_option maxRecDepth 7500

def Wn : ℕ := 706 * 2^47
def W : ℚ := Wn

theorem weight : 1 ≤ W := by
  have h : 1 ≤ Wn := by decide +kernel
  unfold W
  exact_mod_cast h

def comparison (q n : ℕ) : Prop :=
  (2^165 * (q+1) * (q+2*(n-1))^24576 * (q^2 + (n^2-1))^4096)^32 <
    (q-1) * n^36930 * ((q-1) * q^31744)^32

def passes (q : ℕ) : Prop := comparison q Wn

theorem clear (d q k p a b r c e : ℚ)
    (hr : r * d = p) (hc : c * q = a) (he : e * q^2 = b) :
    (k * (r * (c^4096)^5 * (c^4096 * q^(2*512) * e^4096))) * (d * q^31744) =
      k * p * a^24576 * b^4096 := by
  have h₁ : (c^4096)^5 * c^4096 = c^24576 := by
    rw [← pow_mul,← pow_add]
  have h₂ : q^(2*512) * q^31744 = q^24576 * (q^2)^4096 := by
    rw [← pow_mul,← pow_add,← pow_add]
  calc
    _ = k * (r*d) * ((c^4096)^5 * c^4096) * e^4096 * (q^(2*512) * q^31744) := by
      ac_rfl
    _ = _ := by
      rw [h₁,h₂,hr,← hc,← he,mul_pow,mul_pow]
      ac_rfl

theorem remove (d q k p a b r c e u : ℚ)
    (hr : r * d = p) (hc : c * q = a) (he : e * q^2 = b)
    (hd : 0 < d) (hq : 0 < q)
    (h : (k * p * a^24576 * b^4096)^32 < u * (d * q^31744)^32) :
    (k * (r * (c^4096)^5 * (c^4096 * q^(2*512) * e^4096)))^32 < u := by
  have hp := pow_pos (mul_pos hd (pow_pos hq 31744)) 32
  apply (mul_lt_mul_iff_left₀ hp).mp
  rw [← mul_pow,clear d q k p a b r c e hr hc he]
  exact h

theorem cast (q n : ℕ) (hq : 1 < q) (hn : 1 ≤ n) (h : comparison q n) :
    ((2:ℚ)^165 * ((q:ℚ)+1) * ((q:ℚ)+2*((n:ℚ)-1))^24576 *
      ((q:ℚ)^2 + ((n:ℚ)^2-1))^4096)^32 <
    ((q:ℚ)-1) * (n:ℚ)^36930 * (((q:ℚ)-1) * (q:ℚ)^31744)^32 := by
  have h₂ : 1 ≤ n^2 := one_le_pow₀ hn
  unfold comparison at h
  have hh := (Nat.cast_lt (α := ℚ)).mpr h
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_sub hq.le,Nat.cast_sub hn,
    Nat.cast_sub h₂,Nat.cast_ofNat,Nat.cast_one] at hh
  exact hh

theorem transfer (q n : ℕ) (hq : 1 < q) (hn : 1 ≤ n) (h : comparison q n) :
    ((2:ℚ)^165 * ((((q:ℚ)+1)/((q:ℚ)-1)) * ((1+2*((n:ℚ)-1)/q)^4096)^5 *
      ((1 + 2*((n:ℚ)-1)/q)^4096 * (q:ℚ)^(2*512) *
      (1+((n:ℚ)^2-1)/(q:ℚ)^2)^4096)))^32 < ((q:ℚ)-1) * (n:ℚ)^36930 := by
  have hq' : 1 < (q:ℚ) := by exact_mod_cast hq
  have hp := zero_lt_one.trans hq'
  refine remove ((q:ℚ)-1) q ((2:ℚ)^165) ((q:ℚ)+1) ((q:ℚ)+2*((n:ℚ)-1))
    ((q:ℚ)^2 + ((n:ℚ)^2-1)) (((q:ℚ)+1)/((q:ℚ)-1))
    (1+2*((n:ℚ)-1)/q) (1+((n:ℚ)^2-1)/(q:ℚ)^2) (((q:ℚ)-1) * (n:ℚ)^36930)
    ?_ ?_ ?_ (sub_pos.mpr hq') hp (cast q n hq hn h)
  · exact div_mul_cancel₀ _ (sub_pos.mpr hq').ne'
  · rw [add_mul,one_mul,div_mul_cancel₀ _ hp.ne']
  · rw [add_mul,one_mul,div_mul_cancel₀ _ (pow_pos hp 2).ne']

theorem test (F : Type) [Field F] [Fintype F] (q : ℕ)
    (hq : Fintype.card F = q) (hp : 1 < q) (h : passes q) :
    ((2:ℚ)^165 * (ratio F * (factor F W ^ 4096)^5 *
      (factor F W ^ 4096 * (Fintype.card F:ℚ)^(2*512) *
        (1+(W^2-1)/(Fintype.card F:ℚ)^2)^4096)))^32 <
      ((Fintype.card F:ℚ)-1) * W^36930 := by
  rw [ratio,factor,hq]
  exact transfer q Wn hp (by decide +kernel) h

end CST2.BlockTest
#print axioms CST2.BlockTest.weight
#print axioms CST2.BlockTest.clear
#print axioms CST2.BlockTest.remove
#print axioms CST2.BlockTest.cast
#print axioms CST2.BlockTest.transfer
#print axioms CST2.BlockTest.test
