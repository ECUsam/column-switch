import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Choose.Basic

/-! A distance certificate for independently sampled rows of the RS mothers.
The exceptional event here concerns nonzero codewords only. -/
namespace CST2.V16Tail

def rate (q k n d Z : ℕ) : ℚ :=
  (q:ℚ)^k * (n.choose (Z+1):ℚ) * (1/(q:ℚ)+(((k-1:ℕ):ℚ)/n)^d)^(Z+1)

theorem rate_eq (q k n d Z : ℕ) :
    rate q k n d Z =
      (q:ℚ)^k * (n.choose (Z+1):ℚ) * (1/(q:ℚ)+(((k-1:ℕ):ℚ)/n)^d)^(Z+1) := rfl

end CST2.V16Tail
