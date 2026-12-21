import DualTurn
import DualTurnOrder
import DualEndPort

/-! The 41 draws going into the second switch read full eight-entry
columns of the first tail. The three fold coordinates determine the
same scalar used by the next endpoint check. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.DualTurn.Switches
open HonestRows HonestBatch ReverseBatch
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

variable {E Y : Type} [Field E] {a : State E Y 65536} (s : Switches a)

def middle (i : Fin 32768) (j : Fin 8) : E :=
  DualEndPort.entries s.first i (order j)

def contract (v : Fin 8 → E) : E :=
  dot (weights order (DualEndPort.draws s.first)) v

theorem leaf_eq (i : Fin 32768) : s.second.leaf i = s.contract (s.middle i) :=
  (s.second_value i).trans (DualEndPort.contraction s.first order i).symm

/-- This implication first replaces the authenticated old values in the
endpoint checks, then uses membership of every draw in its frozen mask. -/
theorem authenticated_wire {x : Fin 108 → E} {y : Fin 41 → Fin 8 → E}
    (ha : s.onWire x (s.contract ∘ y))
    (h₀ : ∀ r, s.first.draw r ∈ a.present ∧ s.first.leaf (s.first.draw r) = x r)
    (h₁ : ∀ r, s.second.draw r ∈ s.first.port.present ∧ s.middle (s.second.draw r) = y r) :
    s.accept := by
  refine s.authenticated (s.onWire_checked ha (fun r => (h₀ r).2) ?_)
    (fun r => (h₀ r).1) (fun r => (h₁ r).1)
  intro r
  exact (s.leaf_eq _).trans (congrArg s.contract (h₁ r).2)

end CST2.DualTurn.Switches
