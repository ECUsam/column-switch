import HybridLocal
import MotherWire

/-!
Wire consequences of the five Hybrid schedules. We use the same set of
draws for the gate charges and for the worst-case authenticated payload.
The numerical mean refers to independent uniform draws with replacement.
-/
namespace CST2.HybridLocalWire
open HybridLocal
open MotherWire
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

def layout (r : Profile) : Schedule :=
  ⟨32, 8, [table 16 (first r).s 256 (by cases r <;> decide) (by cases r <;> decide),
    table 15 middle.s 192, table 13 last.s 168]⟩

/-- Each added head draw in this range raises the maximum by 512 bytes. -/
theorem ceiling (r : Profile) :
    fixed (layout r) 2 = 10152 ∧ terminalSize (layout r) = 256 ∧
    cap (layout r) 2 = 103528 + 512 * ((first r).s - 108) := by
  cases r <;> decide +kernel

theorem tight (r : Profile) :
    (∀ q, wire (layout r) 2 q ≤ 103528 + 512 * ((first r).s - 108)) ∧
    wire (layout r) 2 spread = 103528 + 512 * ((first r).s - 108) := by
  rw [← (ceiling r).2.2]
  exact wire_max _ _

theorem differences :
    cap (layout .j118) 2 = cap (layout .hybrid) 2 + 5120 ∧
    cap (layout .j117) 2 = cap (layout .hybrid) 2 + 4608 ∧
    cap (layout .j115) 2 = cap (layout .hybrid) 2 + 3584 ∧
    cap (layout .j108) 2 = cap (layout .hybrid) 2 := by decide +kernel

def hit (s j : ℕ) : ℚ := 1 - (((2:ℚ)^j-1)/2^j)^s

def nodes (s j : ℕ) : ℚ := 2^j * hit s j

def internal (s : ℕ) : ℕ → ℚ
  | 0 => 0
  | h+1 => internal s h + nodes s h

def meanTree (t : Table) : ℚ :=
  let leaves := nodes t.draws t.depth
  t.width * leaves + 32 * (1 + internal t.draws t.depth - leaves)

def meanKiB (r : Profile) : ℚ :=
  ((fixed (layout r) 2 : ℚ) + ((layout r).tables.map meanTree).sum) / 1024

/-- Rational intervals with endpoints in units of 1/1000 KiB. -/
def lower : Profile → ℕ
  | .hybrid | .j108 => 96421
  | .j117 => 100596
  | .j118 => 101058
  | .j115 => 99671

theorem intervals (r : Profile) :
    lower r < 1000 * meanKiB r ∧ 1000 * meanKiB r < (lower r : ℚ) + 1 := by
  cases r <;> decide +kernel

end CST2.HybridLocalWire
#print axioms CST2.HybridLocalWire.ceiling
#print axioms CST2.HybridLocalWire.tight
#print axioms CST2.HybridLocalWire.differences
#print axioms CST2.HybridLocalWire.intervals
