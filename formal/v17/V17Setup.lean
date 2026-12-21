import V17Cost
import V16Concrete

/-! Setup on physical words. This bound covers a retry timeout, a
distance failure and the two simultaneous list certificates. -/
open scoped Classical
noncomputable section
namespace CST2.V17Setup
open V16Concrete V16Theorem V16Hybrid V16RankComplete V16TailDigits
open DualRegister V16Parse ProductAverage
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 1024
variable {Spec F K Ω : Type} {p t : ℕ} [Field F] [Field K] [Fintype F] [Fintype K]
    [Algebra F K] [CharP F p] [Fintype Ω] [Nonempty Ω] (l : Logs Spec Ω)
    (c : Config Spec F K p) (b : Blocks Ω) (a : Messages F K Ω t)

omit [Algebra F K] in
theorem physical :
    prob (V16ListWords.exception c.prime (digits c) b) ≤ 33/2^163 :=
  (V16ListWords.charge c.prime (digits c) b).trans (V17Cost.sharp c.prime c.size)

theorem combined :
    prob (setup l (decode c b a) (excluded c b)) < 33/2^163 + (1/2^169 + 1/2^255) := by
  have h := raw l c b a
  refine lt_of_le_of_lt (V16Rank.combine (physical c b) le_rfl ?_) (add_lt_add_right h _)
  rintro w ((ht|hl)|hc)
  · exact .inr (.inl ht)
  · exact .inl hl
  · exact .inr (.inr hc)

theorem rounded :
    prob (setup l (decode c b a) (excluded c b)) < (4127/1000)/2^160 :=
  (combined l c b a).trans (by decide +kernel)

end CST2.V17Setup
