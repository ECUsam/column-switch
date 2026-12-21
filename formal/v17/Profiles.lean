import Mathlib.Data.Nat.Choose.Basic

/-! Eight integer specializations of the two fractions in Section 4.
The four public head tuples follow audit/anchor_audit.py. They assume
their stated field cardinalities and scalar list certificates. -/
namespace CST2.Profiles

def Fits (q Q n T L a b m : ℕ) : Prop :=
  let c := q - (n-T)
  let J := q*L/c
  let u := c^3 * (Q*m*(m-1)*(m-n))
  let t := (a+b)*J.choose 2*m*(m-1)*(m-n)*c^3 + b*(q^2*L)^3
  let v := c*q^4*Q*Q
  let r := (2*J+m)*c*q^4*Q + L*q*Q^2 + 2*L*q^6
  0 < u * v ∧ t < u ∧ 1000*2^128*(t*v+r*u) < 652*(u*v)

def packed (p n T L a b : ℕ) : Prop :=
  Fits (p^2) (p^6) n T L a b (7*2^53)

theorem babyFast : packed 2013265921 (2^18) 92714 2530 4 15 := by
  unfold packed Fits
  simp only [Nat.choose_two_right]
  decide +kernel

theorem babyBlock : packed 2013265921 (2^18) 98424 2455 4 15 := by
  unfold packed Fits
  simp only [Nat.choose_two_right]
  decide +kernel

theorem babySwift : packed 2013265921 (2^16) 35714 2530 5 14 := by
  unfold packed Fits
  simp only [Nat.choose_two_right]
  decide +kernel

theorem babyDense16 : packed 2013265921 (2^16) 32318 2530 5 14 := by
  unfold packed Fits
  simp only [Nat.choose_two_right]
  decide +kernel

theorem koalaFast : packed 2130706433 (2^18) 92714 2530 4 15 := by
  unfold packed Fits
  simp only [Nat.choose_two_right]
  decide +kernel

theorem koalaBlock : packed 2130706433 (2^18) 98424 2455 4 15 := by
  unfold packed Fits
  simp only [Nat.choose_two_right]
  decide +kernel

theorem koalaSwift : packed 2130706433 (2^16) 35714 2530 5 14 := by
  unfold packed Fits
  simp only [Nat.choose_two_right]
  decide +kernel

theorem koalaDense16 : packed 2130706433 (2^16) 32318 2530 5 14 := by
  unfold packed Fits
  simp only [Nat.choose_two_right]
  decide +kernel

end CST2.Profiles
#print axioms CST2.Profiles.babyFast
#print axioms CST2.Profiles.babyBlock
#print axioms CST2.Profiles.babySwift
#print axioms CST2.Profiles.babyDense16
#print axioms CST2.Profiles.koalaFast
#print axioms CST2.Profiles.koalaBlock
#print axioms CST2.Profiles.koalaSwift
#print axioms CST2.Profiles.koalaDense16
