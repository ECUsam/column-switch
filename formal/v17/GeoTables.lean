import GeoCriterion
import GeoSmall

/-! All nine parameter families over both quadratic Bear fields. -/
namespace CST2.GeoTables
open TensorSetup TensorCover
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 100000

theorem swiftHead {q : ℕ} (hq : q = 2013265921^2 ∨ q = 2130706433^2) :
    Checked (parameters q 8 16384 65536 1 19456) := by
  apply GeoCriterion.check _ 19 45 2048 19 1 2
  · rcases hq with rfl|rfl <;> unfold GeoCriterion.numbers <;> decide +kernel
  · change 1 ≤ 2
    decide
  · change 2 ≤ 2048
    decide
  · intro M hm
    have i := Finset.mem_Icc.mp hm
    change 2 ≤ M ∧ M ≤ 2048 at i
    have hw : (if (1:ℕ) = 1 ∧ M = 1 then 1 else 2048) ≤ 2048 := by split <;> decide
    have h : 8*M ≤ ((19457*M+2048-1)/2048) ∧ ((19457*M+2048-1)/2048) ≤ 32*M ∧
        19*M+1 ≤ 2*((19457*M+2048-1)/2048) := by omega
    exact ⟨h.1,h.2.1,h.2.2,hw⟩
  · intro M hm lt
    have i := Finset.mem_Icc.mp hm
    change 2 ≤ M ∧ M ≤ 2048 at i
    omega

theorem swiftMid {q : ℕ} (hq : q = 2013265921^2 ∨ q = 2130706433^2) :
    Checked (parameters q 8 2048 32768 1 2432) := by
  apply GeoCriterion.check _ 19 237 256 19 1 3
  · rcases hq with rfl|rfl <;> unfold GeoCriterion.numbers <;> decide +kernel
  · change 1 ≤ 2
    decide
  · change 2 ≤ 256
    decide
  · intro M hm
    have i := Finset.mem_Icc.mp hm
    change 2 ≤ M ∧ M ≤ 256 at i
    have hw : (if (1:ℕ) = 1 ∧ M = 1 then 1 else 256) ≤ 256 := by split <;> decide
    have h : 8*M ≤ ((2433*M+256-1)/256) ∧ ((2433*M+256-1)/256) ≤ 128*M ∧
        19*M+1 ≤ 2*((2433*M+256-1)/256) := by omega
    exact ⟨h.1,h.2.1,h.2.2,hw⟩
  · intro M hm lt
    have i := Finset.mem_Icc.mp hm
    change 2 ≤ M ∧ M ≤ 256 at i
    have eq : M = 2 := by omega
    subst M
    exact GeoSmall.second hq

theorem swiftLast {q : ℕ} (hq : q = 2013265921^2 ∨ q = 2130706433^2) :
    Checked (parameters q 8 256 8192 1 304) := by
  apply GeoCriterion.check _ 19 493 32 19 1 3
  · rcases hq with rfl|rfl <;> unfold GeoCriterion.numbers <;> decide +kernel
  · change 1 ≤ 2
    decide
  · change 2 ≤ 32
    decide
  · intro M hm
    have i := Finset.mem_Icc.mp hm
    change 2 ≤ M ∧ M ≤ 32 at i
    have hw : (if (1:ℕ) = 1 ∧ M = 1 then 1 else 32) ≤ 32 := by split <;> decide
    have h : 8*M ≤ ((305*M+32-1)/32) ∧ ((305*M+32-1)/32) ≤ 256*M ∧
        19*M+1 ≤ 2*((305*M+32-1)/32) := by omega
    exact ⟨h.1,h.2.1,h.2.2,hw⟩
  · intro M hm lt
    have i := Finset.mem_Icc.mp hm
    change 2 ≤ M ∧ M ≤ 32 at i
    have eq : M = 2 := by omega
    subst M
    exact GeoSmall.third hq

theorem denseHead {q : ℕ} (hq : q = 2013265921^2 ∨ q = 2130706433^2) :
    Checked (parameters q 16 16384 65536 1 18432) := by
  apply GeoCriterion.check _ 36 92 1024 36 2 2
  · rcases hq with rfl|rfl <;> unfold GeoCriterion.numbers <;> decide +kernel
  · change 1 ≤ 1
    decide
  · change 1 ≤ 1024
    decide
  · intro M hm
    have i := Finset.mem_Icc.mp hm
    change 1 ≤ M ∧ M ≤ 1024 at i
    have hw : (if (1:ℕ) = 1 ∧ M = 1 then 1 else 1024) ≤ 1024 := by split <;> decide
    have h : 16*M ≤ ((18433*M+1024-1)/1024) ∧ ((18433*M+1024-1)/1024) ≤ 64*M ∧
        36*M+2 ≤ 2*((18433*M+1024-1)/1024) := by omega
    exact ⟨h.1,h.2.1,h.2.2,hw⟩
  · intro M hm lt
    have i := Finset.mem_Icc.mp hm
    change 1 ≤ M ∧ M ≤ 1024 at i
    have eq : M = 1 := by omega
    subst M
    exact GeoSmall.first hq

theorem denseMid {q : ℕ} (hq : q = 2013265921^2 ∨ q = 2130706433^2) :
    Checked (parameters q 16 2048 32768 1 2432) := by
  apply GeoCriterion.check _ 38 474 128 38 2 1
  · rcases hq with rfl|rfl <;> unfold GeoCriterion.numbers <;> decide +kernel
  · change 1 ≤ 1
    decide
  · change 1 ≤ 128
    decide
  · intro M hm
    have i := Finset.mem_Icc.mp hm
    change 1 ≤ M ∧ M ≤ 128 at i
    have hw : (if (1:ℕ) = 1 ∧ M = 1 then 1 else 128) ≤ 128 := by split <;> decide
    have h : 16*M ≤ ((2433*M+128-1)/128) ∧ ((2433*M+128-1)/128) ≤ 256*M ∧
        38*M+2 ≤ 2*((2433*M+128-1)/128) := by omega
    exact ⟨h.1,h.2.1,h.2.2,hw⟩
  · intro M hm lt
    have i := Finset.mem_Icc.mp hm
    change 1 ≤ M ∧ M ≤ 128 at i
    omega

theorem denseLast {q : ℕ} (hq : q = 2013265921^2 ∨ q = 2130706433^2) :
    Checked (parameters q 16 256 8192 1 304) := by
  apply GeoCriterion.check _ 38 986 16 38 2 1
  · rcases hq with rfl|rfl <;> unfold GeoCriterion.numbers <;> decide +kernel
  · change 1 ≤ 1
    decide
  · change 1 ≤ 16
    decide
  · intro M hm
    have i := Finset.mem_Icc.mp hm
    change 1 ≤ M ∧ M ≤ 16 at i
    have hw : (if (1:ℕ) = 1 ∧ M = 1 then 1 else 16) ≤ 16 := by split <;> decide
    have h : 16*M ≤ ((305*M+16-1)/16) ∧ ((305*M+16-1)/16) ≤ 512*M ∧
        38*M+2 ≤ 2*((305*M+16-1)/16) := by omega
    exact ⟨h.1,h.2.1,h.2.2,hw⟩
  · intro M hm lt
    have i := Finset.mem_Icc.mp hm
    change 1 ≤ M ∧ M ≤ 16 at i
    omega

theorem scoreHead {q : ℕ} (hq : q = 2013265921^2 ∨ q = 2130706433^2) :
    Checked (parameters q 16 16384 65536 2 39936) := by
  apply GeoCriterion.check _ 39 89 1024 39 1 2
  · rcases hq with rfl|rfl <;> unfold GeoCriterion.numbers <;> decide +kernel
  · change 1 ≤ 2
    decide
  · change 2 ≤ 2048
    decide
  · intro M hm
    have i := Finset.mem_Icc.mp hm
    change 2 ≤ M ∧ M ≤ 2048 at i
    have hw : (if (2:ℕ) = 1 ∧ M = 1 then 1 else 1024) ≤ 1024 := by split <;> decide
    have h : 16*M ≤ ((39937*M+2048-1)/2048) ∧ ((39937*M+2048-1)/2048) ≤ 64*M ∧
        39*M+1 ≤ 2*((39937*M+2048-1)/2048) := by omega
    exact ⟨h.1,h.2.1,h.2.2,hw⟩
  · intro M hm lt
    have i := Finset.mem_Icc.mp hm
    change 2 ≤ M ∧ M ≤ 2048 at i
    omega

theorem scoreMid {q : ℕ} (hq : q = 2013265921^2 ∨ q = 2130706433^2) :
    Checked (parameters q 16 2048 32768 2 5120) := by
  apply GeoCriterion.check _ 40 472 128 40 2 2
  · rcases hq with rfl|rfl <;> unfold GeoCriterion.numbers <;> decide +kernel
  · change 1 ≤ 2
    decide
  · change 2 ≤ 256
    decide
  · intro M hm
    have i := Finset.mem_Icc.mp hm
    change 2 ≤ M ∧ M ≤ 256 at i
    have hw : (if (2:ℕ) = 1 ∧ M = 1 then 1 else 128) ≤ 128 := by split <;> decide
    have h : 16*M ≤ ((5121*M+256-1)/256) ∧ ((5121*M+256-1)/256) ≤ 256*M ∧
        40*M+2 ≤ 2*((5121*M+256-1)/256) := by omega
    exact ⟨h.1,h.2.1,h.2.2,hw⟩
  · intro M hm lt
    have i := Finset.mem_Icc.mp hm
    change 2 ≤ M ∧ M ≤ 256 at i
    omega

theorem scoreLast {q : ℕ} (hq : q = 2013265921^2 ∨ q = 2130706433^2) :
    Checked (parameters q 16 256 8192 2 640) := by
  apply GeoCriterion.check _ 40 984 16 40 2 3
  · rcases hq with rfl|rfl <;> unfold GeoCriterion.numbers <;> decide +kernel
  · change 1 ≤ 2
    decide
  · change 2 ≤ 32
    decide
  · intro M hm
    have i := Finset.mem_Icc.mp hm
    change 2 ≤ M ∧ M ≤ 32 at i
    have hw : (if (2:ℕ) = 1 ∧ M = 1 then 1 else 16) ≤ 16 := by split <;> decide
    have h : 16*M ≤ ((641*M+32-1)/32) ∧ ((641*M+32-1)/32) ≤ 512*M ∧
        40*M+2 ≤ 2*((641*M+32-1)/32) := by omega
    exact ⟨h.1,h.2.1,h.2.2,hw⟩
  · intro M hm lt
    have i := Finset.mem_Icc.mp hm
    change 2 ≤ M ∧ M ≤ 32 at i
    have eq : M = 2 := by omega
    subst M
    exact GeoSmall.last hq

end CST2.GeoTables
#print axioms CST2.GeoTables.swiftHead
#print axioms CST2.GeoTables.swiftMid
#print axioms CST2.GeoTables.swiftLast
#print axioms CST2.GeoTables.denseHead
#print axioms CST2.GeoTables.denseMid
#print axioms CST2.GeoTables.denseLast
#print axioms CST2.GeoTables.scoreHead
#print axioms CST2.GeoTables.scoreMid
#print axioms CST2.GeoTables.scoreLast
