import GoldGap

/-! At an invertible two-output gate, equality on both outputs is
exactly equality of the input pair. A collision on just one output
is fresh and contributes a single unit, irrespective of multiplicity. -/
open Finset
noncomputable section
namespace CST2.GoldPhysical
open GoldGap
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

abbrev Pair := Bool × Bool
def both (p : Pair) : ℚ := if p.1 && p.2 then 1 else 0
def fresh (p : Pair) := p.1 != p.2
def cost (p q r : Pair) := D/3*(both p+both q+both r) +
  if fresh p || fresh q || fresh r then 1 else 0
def extended (p q : Pair) := (p.1 = true → q.1 = true) ∧ (p.2 = true → q.2 = true)

theorem first (p u q r : Pair) (h : extended p u) :
    cost p q r ≤ cost u q r := by
  have he : ∀ a b c d e : Bool, extended (a,b) (c,d) →
      D/3*both (a,b) + (if fresh (a,b) || e then 1 else 0) ≤
      D/3*both (c,d) + (if fresh (c,d) || e then 1 else 0) := by unfold extended; decide +kernel
  have hi := he p.1 p.2 u.1 u.2 (fresh q || fresh r) h
  simp only [cost,Bool.or_assoc]
  linarith

theorem cycle (p q r : Pair) : cost p q r = cost q r p := by
  unfold cost
  rw [show (fresh p || fresh q || fresh r) = (fresh q || fresh r || fresh p) by
    simp [Bool.or_comm,Bool.or_assoc]]
  ring

theorem mono {p q r u v w : Pair} (a : extended p u) (b : extended q v) (c : extended r w) :
    cost p q r ≤ cost u v w := by
  calc
    _ ≤ cost u q r := first _ _ _ _ a
    _ = cost q r u := cycle _ _ _
    _ ≤ cost v r u := first _ _ _ _ b
    _ = cost r u v := cycle _ _ _
    _ ≤ cost w u v := first _ _ _ _ c
    _ = _ := cycle _ _ _

def ind (p : Bool) : ℚ := if p then 1 else 0

theorem twice : ∀ a b : Bool,
    cost (true,true) (a,b) (a,b) ≤ D/3+(D/3+1)*(ind a+ind b) := by decide +kernel

theorem diagonal : cost (true,true) (true,true) (true,true) = D := by decide +kernel

end CST2.GoldPhysical
#print axioms CST2.GoldPhysical.first
#print axioms CST2.GoldPhysical.cycle
#print axioms CST2.GoldPhysical.mono
#print axioms CST2.GoldPhysical.twice
#print axioms CST2.GoldPhysical.diagonal
