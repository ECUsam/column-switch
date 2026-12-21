import HybridArkNumbers
import HybridDKTParameters

/-! Consistency checks for the paper parameters, independent of the
shifted-height certificate. Only the generic finite-sum conversion lemma
is reused. The DKT scalar theorem has no B_Z term in its conclusion. -/
open Finset
namespace CST2.HybridDKT
open HybridArkNumbers (sumTo_eq)
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

/-- The local summand from DKT (20), with the positive parts taken after
adding 1. The outer natural subtraction cannot truncate on the support. -/
def cost (m b s : ℕ) : ℕ :=
  (s+1)*(b+1) - (2*s+1-m)*(s+b+1-m)

theorem cost_exact (m b s : ℕ) (hs : s < m) :
    cost m b s + (2*s+1-m)*(s+b+1-m) = (s+1)*(b+1) := by
  exact Nat.sub_add_cancel (Nat.mul_le_mul (by omega) (by omega))

def localRank (m b : ℕ) : ℕ := ∑ s ∈ range m, cost m b s

/-- n times the rational coefficient count ν_coef in equation (28). -/
def dimension (k T m b j : ℕ) : ℕ :=
  ∑ i ∈ range (j+1), (min i b+1) * (m*T-(k-1)*i)

theorem local_count : localRank 6895 3121 = 50769067986 := by
  rw [localRank, sumTo_eq]
  decide +kernel

theorem global_count :
    dimension 16384 30920 6895 3121 13014 = 3375377454865654 := by
  rw [dimension, sumTo_eq]
  decide +kernel

theorem challenge_degree :
    let r := 65536 * localRank 6895 3121
    let d := dimension 16384 30920 6895 3121 13014
    r < d ∧ max 1 (r * 13014 / (d-r)) = 898795 := by
  simp only [local_count, global_count]
  decide +kernel

end CST2.HybridDKT
#print axioms CST2.HybridDKT.cost_exact
#print axioms CST2.HybridDKT.local_count
#print axioms CST2.HybridDKT.global_count
#print axioms CST2.HybridDKT.challenge_degree
