import Anchor
import RecordGeometry
import Small

/-!
Single-anchor theorem on a frozen table, with nominal length n.
No bound on the number of parents or records, incidence hypothesis,
or assumption on the distribution of the response is required.
-/
open Finset Module
open scoped Classical
noncomputable section
namespace CST2.Head
open Tensor Lift Coordinates RecordGeometry
set_option maxHeartbeats 1100000

/-- Scale the incidence count with A = q²L/c, retaining the floor for J. -/
theorem anchor_scale {q c Q L p s a b m n bad total : ℕ}
    (hp : p ≤ q*L/c) (hs : c*s ≤ q^2*L)
    (h : Q*m*(m-1)*(m-n)*bad ≤
      ((a+b)*p.choose 2*m*(m-1)*(m-n) + b*s^3)*total) :
    c^3 * (Q*m*(m-1)*(m-n)*bad) ≤
    ((a+b)*(q*L/c).choose 2*m*(m-1)*(m-n)*c^3 + b*(q^2*L)^3)*total := by
  have h₁ : p.choose 2 ≤ (q*L/c).choose 2 := Nat.choose_le_choose 2 hp
  calc
    _ ≤ c^3 * (((a+b)*p.choose 2*m*(m-1)*(m-n) + b*s^3)*total) :=
      Nat.mul_le_mul_left _ h
    _ = ((a+b)*p.choose 2*m*(m-1)*(m-n)*c^3 + b*(c*s)^3)*total := by ring
    _ ≤ _ := by
      apply Nat.mul_le_mul_right
      apply Nat.add_le_add
      · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₁))))
      · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 3)

variable {F N : Type} [Field F] [Fintype F] [Fintype N] {a b T L n m : ℕ}
  {D : N → Word Bool b → F}

/-- For this concrete table a valid seed separates all parents and
controls the number of distinct image directions through every point. -/
def Valid (K : Type) [Field K] [Algebra F K] (D : N → Word Bool b → F)
    (Y : N → Word Bool a → F) (T m : ℕ) (z : Word K a × Word K b) : Prop :=
  Anchor.good ((parentsAt F D Y T).image (embed K))
    (recordsOne (chart F K (Word Bool a)) D Y T)
    (fun s => embed K (rep F D Y s))
    (direction (chart F K (Word Bool a)) D Y) m z

/-- Lemma 4.2. Multiply the probability inequality by
c³ Q m(m−1)(m−n) and the number of seeds. For n ≥ 1, m > n
all factors are positive. No cubic-extension hypothesis is needed. -/
theorem lemma42 (K : Type) [Field K] [Fintype K] [Algebra F K]
    (hL : ListBound F D T L) (hq : L < Fintype.card F)
    (hN : Fintype.card N ≤ n) (hn : n - T < Fintype.card F)
    (hm : n < m) (Y : N → Word Bool a → F) :
    let q := Fintype.card F
    let Q := Fintype.card K
    let c := q - (n-T)
    let J := q*L/c
    let bad := univ.filter fun z => ¬ Valid K D Y T m z
    c^3 * (Q*m*(m-1)*(m-n)*bad.card) ≤
      ((a+b)*J.choose 2*m*(m-1)*(m-n)*c^3 + b*(q^2*L)^3) *
        Fintype.card (Word K a × Word K b) := by
  intro q Q c J bad
  let φ := chart F K (Word Bool a)
  let P := (parentsAt F D Y T).image (embed K)
  let S := recordsOne φ D Y T
  let X := fun s => embed K (rep F D Y s)
  let d := direction φ D Y
  have hn' : Fintype.card N - T < q := by omega
  have hc : c ≤ q - (Fintype.card N - T) := by omega
  have hp : P.card ≤ J := by
    apply card_image_le.trans
    have h := parents_card_le hL hq hn' Y
    apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hn)).mpr
    exact (Nat.mul_le_mul_left _ hc).trans
      ((Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hn')).mp h)
  have hs : c*S.card ≤ q^2*L :=
    (Nat.mul_le_mul_right S.card hc).trans (records hL hq hn' Y K 1)
  apply anchor_scale hp hs
  by_cases h : 2 ≤ n
  · exact Anchor.bound_of_cap P S X d n m h (fun _ hr => Residual.direction_rank hr)
      (fun Z => (RecordGeometry.cap K hL hq Y Z).trans hN)
  · exact Anchor.bound_small P S X d n m
      (small_records (D := D) (T := T) K Y hN (by omega)) hm

/-- A sufficient condition for existence:
this corollary uses only the strict numerical test ε_anc < 1. -/
theorem exists_anchor (K : Type) [Field K] [Fintype K] [Algebra F K]
    (hL : ListBound F D T L) (hq : L < Fintype.card F)
    (hN : Fintype.card N ≤ n) (hn : n - T < Fintype.card F)
    (hm : n < m) (Y : N → Word Bool a → F)
    (budget :
      let q := Fintype.card F
      let Q := Fintype.card K
      let c := q - (n-T)
      let J := q*L/c
      (a+b)*J.choose 2*m*(m-1)*(m-n)*c^3 + b*(q^2*L)^3 <
        c^3 * (Q*m*(m-1)*(m-n))) :
    ∃ z, Valid K D Y T m z := by
  by_contra! h
  have he := lemma42 K hL hq hN hn hm Y
  simp only [h, not_false_eq_true, filter_true, card_univ, ← Nat.mul_assoc] at he
  have ht : 0 < Fintype.card (Word K a × Word K b) := by
    rw [Fintype.card_prod, word_card, word_card]
    exact Nat.mul_pos (pow_pos Fintype.card_pos _) (pow_pos Fintype.card_pos _)
  have hl := Nat.mul_lt_mul_of_pos_right budget ht
  simp only [← Nat.mul_assoc] at hl
  exact hl.not_ge he

end CST2.Head
#print axioms CST2.Head.anchor_scale
#print axioms CST2.Head.lemma42
#print axioms CST2.Head.exists_anchor
