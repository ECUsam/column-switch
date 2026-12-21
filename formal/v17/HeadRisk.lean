import FinishHead
import HeadBound
import ProductAverage

/-! B.1 applied to the finite head experiment. Fix the visible table.
The declarations may depend on the anchor seed. After both draws, take
the union over all accepted continuations with these declarations and
no tail failure. The probability below is unconditional. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.HeadRisk
open Tensor Coordinates CST2.Bind Head FinishHead
set_option maxHeartbeats 2800000
set_option maxRecDepth 8000

variable {F K N C : Type} [Field F] [Field K] [Algebra F K]
  [Fintype F] [Fintype K] [Fintype N] [Fintype C] {a b n m T L : ℕ}
  {D : N → Word Bool b → F} {Y : N → Word Bool a → F}

abbrev SeedSpace (K : Type) (a b : ℕ) := Word K a × Word K b
abbrev Space (K C : Type) (a b : ℕ) := SeedSpace K a b × Draw K C a

/-- An accepted continuation with no charged tail event either gives
the unique parent and its evaluation or witnesses this event. No
particular rule for choosing the continuation needs to be fixed. -/
def failure (D : N → Word Bool b → F) (Y : N → Word Bool a → F) (T : ℕ)
    (q₀ : SeedSpace K a b → Claim F K a b) (q : SeedSpace K a b → C → Claim F K a b)
    (p : Space K C a b) : Prop :=
  ∃ v : K, ∃ o : Opening C D Y T p.1 v,
      o.q₀ = q₀ p.1 ∧ o.q = q p.1 ∧ o.w = p.2 ∧ o.accept ∧ ¬o.tail.bad ∧
        ¬ReverseChain.correct (HeadExtract.W D Y T p.1 v) o.reader o.answer o.out

variable (q₀ : SeedSpace K a b → Claim F K a b) (q : SeedSpace K a b → C → Claim F K a b)
  (star : SeedSpace K a b → C) (val : SeedSpace K a b → Word Bool a → K)
  (ha : ∀ z, q z (star z) = query F (chi b z.2) (val z))

theorem covered (hL : ListBound F D T L) (hq : L < Fintype.card F) (m : ℕ) :
    univ.filter (failure D Y T q₀ q) ⊆
      jointBad (Valid K D Y T m) (fun z => sampleFailures D Y T (q₀ z) (q z)) := by
  intro p hp
  obtain ⟨v,o,h₀,hq',hw,acc,tail,hfail⟩ := (mem_filter.mp hp).2
  apply mem_jointBad.mpr
  by_contra h
  apply hfail
  apply o.correct (m := m) hL hq acc
  unfold Opening.bad
  rintro (h₁|h₂|h₃)
  · exact h (.inl h₁)
  · rw [h₀,hq',hw] at h₂
    exact h (.inr h₂)
  · exact tail h₃

include ha in
/-- General floor-J estimate transferred to actual extraction failure
of a projected opening. Keep both denominators cleared. -/
theorem adaptive (hL : ListBound F D T L) (hq : L < Fintype.card F)
    (hN : Fintype.card N ≤ n) (hn : n - T < Fintype.card F) (hm : n < m)
    (hk : Fintype.card K = Fintype.card F ^ 3) (Y : N → Word Bool a → F) :
    let f := Fintype.card F
    let Q := Fintype.card K
    let c := f - (n-T)
    let J := f*L/c
    let u := c^3 * (Q*m*(m-1)*(m-n))
    let t := (a+b)*J.choose 2*m*(m-1)*(m-n)*c^3 + b*(f^2*L)^3
    let v := c*f^4*Q*Q
    let r := (2*J+m)*c*f^4*Q + L*f*Q^2 + 2*L*f^6
    u * v * (univ.filter (failure D Y T q₀ q)).card ≤
      (t*v + r*u)*Fintype.card (Space K C a b) := by
  intro f Q c J u t v r
  exact (Nat.mul_le_mul_left (u*v) (card_le_card (covered q₀ q hL hq m))).trans
    (adaptive_anchor hL hq hN hn hm hk Y q₀ q star val ha)

include ha in
/-- The certified bound for a single two-stage head experiment. This
does not union over repeated independent attempts at either stream. -/
theorem certified (hL : ListBound F D T L) (hq : L < Fintype.card F)
    (hN : Fintype.card N ≤ n) (hn : n - T < Fintype.card F) (hm : n < m)
    (hk : Fintype.card K = Fintype.card F ^ 3) (Y : N → Word Bool a → F)
    (cert : Profiles.Fits (Fintype.card F) (Fintype.card K) n T L a b m) :
    ProductAverage.prob (failure D Y T q₀ q) ≤ (652:ℚ) / (1000 * 2^128) := by
  have hc := apply_ratio cert.1 cert.2.2 (adaptive q₀ q star val ha hL hq hN hn hm hk Y)
  have hp : 0 < Fintype.card (Space K C a b) := by
    change 0 < Fintype.card ((Word K a × Word K b) × ((Word Bool a → K) × (C → K)))
    rw [Fintype.card_prod, Fintype.card_prod, word_card, word_card, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_fun]
    exact Nat.mul_pos (Nat.mul_pos (pow_pos Fintype.card_pos _) (pow_pos Fintype.card_pos _))
      (Nat.mul_pos (pow_pos Fintype.card_pos _) (pow_pos Fintype.card_pos _))
  unfold ProductAverage.prob
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr hp) (by positivity)).mpr
  rw [mul_comm _ (1000 * 2^128)]
  exact_mod_cast hc

end CST2.HeadRisk
#print axioms CST2.HeadRisk.covered
#print axioms CST2.HeadRisk.adaptive
#print axioms CST2.HeadRisk.certified
