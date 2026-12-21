import CodeJohnson
import Mathlib.Data.Nat.Choose.Basic

/-! Johnson applications in the packed and additive tables. All finite
parameter checks are exact. Block and Swift use the separate zero-bound
certificate. Their setup failure probabilities are not a Johnson input. -/
open Finset
noncomputable section
namespace CST2.CodeBounds
open CodeJohnson

def valid (k n Z T L : ℕ) : Prop :=
  0 < k ∧ k-1 ≤ Z ∧ Z < T ∧ T ≤ n ∧ 0 < L ∧
    n * (T-Z) < L * (T^2-n*Z) ∧
    L.choose 2 < 2013265921^2 ∧ L.choose 2 < 2130706433^2

theorem parameters :
    valid 32768 262144 32767 92714 2530 ∧
    valid 32768 262144 36929 98424 2455 ∧
    valid 16384 65536 19456 35714 2530 ∧
    valid 2048 32768 2432 8932 2530 ∧
    valid 256 8192 304 1580 2530 := by
  simp only [valid,Nat.choose_two_right]
  decide +kernel

variable {ι V : Type} [Fintype ι] [DecidableEq ι]

theorem fast (s : Finset V) (hit : V → Finset ι) (hn : Fintype.card ι = 262144)
    (hh : ∀ v ∈ s, 92714 ≤ (hit v).card)
    (hp : ∀ v ∈ s, ∀ w ∈ s, v ≠ w → (hit v ∩ hit w).card ≤ 32767) :
    s.card < 2530 :=
  johnson s hit hn hh hp (by decide +kernel) (by decide +kernel)

theorem block (s : Finset V) (hit : V → Finset ι) (hn : Fintype.card ι = 262144)
    (hh : ∀ v ∈ s, 98424 ≤ (hit v).card)
    (hp : ∀ v ∈ s, ∀ w ∈ s, v ≠ w → (hit v ∩ hit w).card ≤ 36929) :
    s.card < 2455 :=
  johnson s hit hn hh hp (by decide +kernel) (by decide +kernel)

theorem swift1 (s : Finset V) (hit : V → Finset ι) (hn : Fintype.card ι = 65536)
    (hh : ∀ v ∈ s, 35714 ≤ (hit v).card)
    (hp : ∀ v ∈ s, ∀ w ∈ s, v ≠ w → (hit v ∩ hit w).card ≤ 19456) :
    s.card < 2530 :=
  johnson s hit hn hh hp (by decide +kernel) (by decide +kernel)

theorem swift2 (s : Finset V) (hit : V → Finset ι) (hn : Fintype.card ι = 32768)
    (hh : ∀ v ∈ s, 8932 ≤ (hit v).card)
    (hp : ∀ v ∈ s, ∀ w ∈ s, v ≠ w → (hit v ∩ hit w).card ≤ 2432) :
    s.card < 2530 :=
  johnson s hit hn hh hp (by decide +kernel) (by decide +kernel)

theorem swift3 (s : Finset V) (hit : V → Finset ι) (hn : Fintype.card ι = 8192)
    (hh : ∀ v ∈ s, 1580 ≤ (hit v).card)
    (hp : ∀ v ∈ s, ∀ w ∈ s, v ≠ w → (hit v ∩ hit w).card ≤ 304) :
    s.card < 2530 :=
  johnson s hit hn hh hp (by decide +kernel) (by decide +kernel)

end CST2.CodeBounds
#print axioms CST2.CodeBounds.parameters
#print axioms CST2.CodeBounds.fast
#print axioms CST2.CodeBounds.block
#print axioms CST2.CodeBounds.swift1
#print axioms CST2.CodeBounds.swift2
#print axioms CST2.CodeBounds.swift3
