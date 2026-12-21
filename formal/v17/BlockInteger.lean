/-! Packed Block. Clear all rational denominators before comparing.
Both tests are closed calculations on natural numbers. -/
namespace CST2.BlockInteger
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 100000
set_option pp.maxSteps 500

def Wn : Nat := 706 * 2^47

def test (q : Nat) : Prop :=
  (2^165*(q+1)*(q+2*(Wn-1))^24576 * (q^2 + (Wn^2-1))^4096)^32 <
  (q-1)*Wn^36930*((q-1)*q^31744)^32

theorem baby : test (2013265921^2) := by
  unfold test Wn
  decide +kernel

theorem koala : test (2130706433^2) := by
  unfold test Wn
  decide +kernel

end CST2.BlockInteger
#print axioms CST2.BlockInteger.baby
#print axioms CST2.BlockInteger.koala
