import ExposureNodes
import ExposureCauchy

/-! The systematic Swift seed meets the full-rank premise for every
set of eight physical rows. No generic-position hypothesis remains. -/
noncomputable section
namespace CST2.ExposureSystematic

theorem full (F : Type) [Field F] (p m : ℕ) [CharP F p]
    (h : m+8 < p) (hb : 8 ≤ m) : ExposureTag.Full (seed F m) 8 :=
  ExposureCauchy.full (pole F) (point F m)
    (distinct F p (lt_of_le_of_lt hb (by omega))) (injective F p m h)
    (by decide) (seed F m) (law F p m h)

end CST2.ExposureSystematic
#print axioms CST2.ExposureSystematic.full
