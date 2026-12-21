import TensorSetup
import ExposureOrder

/-! E.2. Reconcile the table parameters indexed by full length and
message size with the per-row tensor shape and its exposure cutoff. -/
namespace CST2.ExposureTable
open TensorSetup

def scalar (q b m n Z lo ρ : ℕ) : TensorCover.Table :=
  ⟨2^n,lo,q,b,m,1,1,ρ,fun M => if M = 1 then 1 else 2^n,ExposureOrder.target 1 n Z⟩

def pair (q b m n D : ℕ) : TensorCover.Table :=
  ⟨2*2^n,2,q,b,m,q+1,3,1,fun _ => 2^n,ExposureOrder.target 2 n D⟩

theorem dense (q m n Z : ℕ) :
    parameters q 16 (16*2^n) (m*2^n) 1 Z = scalar q 16 m n Z 1 1 := by
  have hk : 16*2^n/16 = 2^n := Nat.mul_div_cancel_left _ (by decide)
  have hm : m*2^n/2^n = m := Nat.mul_div_cancel _ (Nat.two_pow_pos n)
  unfold parameters scalar ExposureOrder.target
  simp [hk,hm]

theorem swift (q m n Z : ℕ) :
    parameters q 8 (8*2^n) (m*2^n) 1 Z = scalar q 8 m n Z 2 2 := by
  have hk : 8*2^n/8 = 2^n := Nat.mul_div_cancel_left _ (by decide)
  have hm : m*2^n/2^n = m := Nat.mul_div_cancel _ (Nat.two_pow_pos n)
  unfold parameters scalar ExposureOrder.target
  simp [hk,hm]

theorem score (q m n D : ℕ) :
    parameters q 16 (16*2^n) (m*2^n) 2 D = pair q 16 m n D := by
  have hk : 16*2^n/16 = 2^n := Nat.mul_div_cancel_left _ (by decide)
  have hm : m*2^n/2^n = m := Nat.mul_div_cancel _ (Nat.two_pow_pos n)
  unfold parameters pair ExposureOrder.target
  simp [hk,hm]

end CST2.ExposureTable
#print axioms CST2.ExposureTable.dense
#print axioms CST2.ExposureTable.swift
#print axioms CST2.ExposureTable.score
