import ChooseFee
import Good

namespace RationalSwitch.Numeric

theorem drawFee {F : Type} [Field F] [Fintype F] (koala compact : Bool)
    (hF : (Fintype.card F : ℚ) = prime koala) {Reply : Type}
    {support : Good.Draw F (degree compact + 1) → Reply → Finset (Fin (points compact))}
    {common : Finset (Fin (points compact)) → Prop}
    (H : Good.Geometry (1024 + degree compact) (degree compact + 1)
      (1024 + 3 * degree compact) 96 support common)
    (E : Good.Draw F (degree compact + 1) → Prop) [DecidablePred E]
    (hE : ∀ ω, E ω → Good.Exceptional (1024 + 3 * degree compact) support common ω) :
    (∑ x, if E x then (1 : ℚ) else 0) ≤
    (Fintype.card (Good.Draw F (degree compact + 1)) : ℚ) * betaBound := by
  refine (Good.allFirstRepliesSum H E hE).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [hF, Nat.cast_ofNat]
  exact (multRates koala compact).le.trans (by decide +kernel)

theorem localFees (koala lite compact : Bool) :
    let p := prime koala
    let n := len lite
    let T := threshold lite
    let L := listCap lite
    max (max (anc p n T L) (proj p n T L))
      (max (multFee p (points compact) (degree compact))
        (max (link p (degree compact)) (2 / p^6))) ≤ betaBound := by
  obtain ⟨_, _, _, ha, hb, hc⟩ := headRates koala lite
  obtain ⟨_, _, hd, he, _⟩ := tailRates koala compact
  refine max_le (max_le ((le_add_of_nonneg_right hb).trans hc.le)
    ((le_add_of_nonneg_left ha).trans hc.le)) ?_
  exact max_le ((multRates koala compact).le.trans (by decide +kernel)) (max_le hd.le he.le)

end RationalSwitch.Numeric
