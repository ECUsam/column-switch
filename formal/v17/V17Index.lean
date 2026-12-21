import V17IndexCover
import V17Rank

/-! The first of the three remaining list events for each tail. -/
open scoped Classical
noncomputable section
namespace CST2.V17Index
open V16Lists V16Tail ProductAverage
set_option maxHeartbeats 2000000

variable {a : Sheet} {F : Type} [Field F] [Fintype F] [NeZero a.n]

theorem projected (ha : Ready a) (x : Fin a.n → F) (hx : Function.Injective x) :
    prob (fun w : Tape F a.n a.d => ¬ V16Lists.projected a (project (k:=a.k) x w)) ≤
      1/2^164 := by
  apply all ha
  intro l _ _ S _ p
  have ht : 0 < tilt a := by
    have hp := ha.truncation.2.2.1
    unfold tilt
    positivity
  have hu : tilt a ≤ 1 := by
    unfold tilt
    rw [div_le_iff₀ (by decide : (0:ℚ) < 1000),one_mul]
    exact_mod_cast ha.truncation.2.2.2.le
  exact V17Rank.fixed (k:=a.k) (l:=l) (d:=a.d) x hx S
    (fun i => (ends (p i)).1) (fun i => (ends (p i)).2)
    (fun i => distinct (p i)) (tilt a) ht hu

end CST2.V17Index
