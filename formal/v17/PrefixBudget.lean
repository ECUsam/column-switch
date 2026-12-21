import KeyCharges

/-! Integer link to the independent exact-arithmetic checker. Each tuple
bounds the three already weighted contributions in units of 10⁻²⁴.
The comparison of the A.3 witness sums to these integers is external. -/
open Finset
noncomputable section
namespace CST2.PrefixBudget
open Charges

abbrev Caps := ℕ × ℕ × ℕ
def caps : List Caps := [
  (1, 1, 23197825074),
  (257063963961, 561204, 2108919564106291211755),
  (328874880853902511, 114480473, 430184488751241156429671),
  (328874880853902511, 114480473, 430184488749437970593229),
  (6, 1, 1349005),
  (675049679157948, 549992582787, 10601252602669316767),
  (675049679157948, 637958764, 10601252602669316767),
  (1860952230160654094, 5056450086, 9608724360508653447971),
  (131007448977, 2556973, 9608724360508653447971),
  (1, 1, 1),
  (742360, 5, 69157019910),
  (23, 1, 3742984),
  (2631934837886479, 142670873993, 29414517644084555910),
  (2631934837886479, 1770097366, 29414517644084555910),
  (942466085555301435, 1828562472, 26660622365338340471575),
  (510781768557, 7094646, 26660622365338340471575),
  (2894370, 12, 191884908188)]

def units (w : Caps) : ℕ → ℕ
  | 1 => w.1
  | 2 => w.2.1
  | 3 => w.2.2
  | _ => 0

def ceiling : ℕ := 430184817626122124812655

def Fits (p : ℕ → ℚ) (w : Caps) : Prop :=
  ∀ i ∈ ({1,2,3} : Finset ℕ),
    p i / (∏ j ∈ Ioc 0 (i+1), δ j) ≤ (units w i : ℚ) / 10^24

def initialCost (p : ℕ → ℚ) :=
  ∑ i ∈ ({1,2,3} : Finset ℕ), p i / (∏ j ∈ Ioc 0 (i+1), δ j)

theorem checked : caps.all (fun w => decide (w.1 + w.2.1 + w.2.2 ≤ ceiling)) = true := by
  decide +kernel

theorem total {w : Caps} (hw : w ∈ caps) :
    (∑ i ∈ ({1,2,3} : Finset ℕ), units w i) ≤ ceiling := by
  have hs : w.1 + w.2.1 + w.2.2 ≤ ceiling := of_decide_eq_true (List.all_eq_true.mp checked w hw)
  simpa [units, add_assoc] using hs

theorem certified {w : Caps} (hw : w ∈ caps) {p : ℕ → ℚ} (h : Fits p w) :
    initialCost p ≤ (ceiling : ℚ)/10^24 := by
  apply le_trans (sum_le_sum h)
  rw [← sum_div, ← Nat.cast_sum]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (total hw)) (by decide +kernel)

theorem feasible {w : Caps} (hw : w ∈ caps) {p : ℕ → ℚ} (h : Fits p w) :
    initialCost p < 1 :=
  lt_of_le_of_lt (certified hw h) (by decide +kernel)

end CST2.PrefixBudget
#print axioms CST2.PrefixBudget.checked
#print axioms CST2.PrefixBudget.total
#print axioms CST2.PrefixBudget.certified
#print axioms CST2.PrefixBudget.feasible
