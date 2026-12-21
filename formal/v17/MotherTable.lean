import MotherAnchor

/-! Two-anchor bound from an actual frozen table and its list guarantee. -/
open Finset Module
open scoped Classical
noncomputable section
namespace CST2.MotherTable
open MotherAnchor Tensor Lift Coordinates RecordGeometry
set_option maxHeartbeats 1100000

/-- Scale the incidence count with A = q²L/c, retaining the floor for J. -/
theorem anchor_scale {q c Q L p s a b m n bad total : ℕ}
    (hp : p ≤ q*L/c) (hs : c*s ≤ q^2*L)
    (h : Q^2*m*(m-1)*(m-n)*bad ≤
      ((a+b)^2*p.choose 2*m*(m-1)*(m-n) + b^2*s^3)*total) :
    c^3 * (Q^2*m*(m-1)*(m-n)*bad) ≤
    ((a+b)^2*(q*L/c).choose 2*m*(m-1)*(m-n)*c^3 + b^2*(q^2*L)^3)*total := by
  have h₁ : p.choose 2 ≤ (q*L/c).choose 2 := Nat.choose_le_choose 2 hp
  calc
    _ ≤ c^3 * (((a+b)^2*p.choose 2*m*(m-1)*(m-n) + b^2*s^3)*total) :=
      Nat.mul_le_mul_left _ h
    _ = ((a+b)^2*p.choose 2*m*(m-1)*(m-n)*c^3 + b^2*(c*s)^3)*total := by ring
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
    (Y : N → Word Bool a → F) (T m : ℕ) (z : Pair K a b) : Prop :=
  MotherAnchor.good ((parentsAt F D Y T).image (embed K))
    (recordsOne (chart F K (Word Bool a)) D Y T)
    (fun s => embed K (rep F D Y s))
    (direction (chart F K (Word Bool a)) D Y) m z

/-- Multiply the probability inequality by
c³ Q² m(m−1)(m−n) and the number of seeds. For n ≥ 2, m > n
all factors are positive. No cubic-extension hypothesis is needed. -/
theorem two_anchors (K : Type) [Field K] [Fintype K] [Algebra F K]
    (hL : ListBound F D T L) (hq : L < Fintype.card F)
    (hN : Fintype.card N ≤ n) (hn : n - T < Fintype.card F)
    (hn2 : 2 ≤ n) (Y : N → Word Bool a → F) :
    let q := Fintype.card F
    let Q := Fintype.card K
    let c := q - (n-T)
    let J := q*L/c
    let bad := univ.filter fun z => ¬ Valid K D Y T m z
    c^3 * (Q^2*m*(m-1)*(m-n)*bad.card) ≤
      ((a+b)^2*J.choose 2*m*(m-1)*(m-n)*c^3 + b^2*(q^2*L)^3) *
        Fintype.card (Pair K a b) := by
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
  exact MotherAnchor.bound P S X d n m hn2 (fun _ hr => Residual.direction_rank hr)
    (fun Z => (RecordGeometry.cap K hL hq Y Z).trans hN)

/-- A sufficient condition for existence:
this corollary uses only the strict numerical test ε_anc < 1. -/
theorem exists_pair (K : Type) [Field K] [Fintype K] [Algebra F K]
    (hL : ListBound F D T L) (hq : L < Fintype.card F)
    (hN : Fintype.card N ≤ n) (hn : n - T < Fintype.card F)
    (hn2 : 2 ≤ n) (Y : N → Word Bool a → F)
    (budget :
      let q := Fintype.card F
      let Q := Fintype.card K
      let c := q - (n-T)
      let J := q*L/c
      (a+b)^2*J.choose 2*m*(m-1)*(m-n)*c^3 + b^2*(q^2*L)^3 <
        c^3 * (Q^2*m*(m-1)*(m-n))) :
    ∃ z, Valid K D Y T m z := by
  by_contra! h
  have he := two_anchors (m := m) K hL hq hN hn hn2 Y
  simp only [h, not_false_eq_true, filter_true, card_univ, ← Nat.mul_assoc] at he
  have ht : 0 < Fintype.card (Pair K a b) := by
    simp only [Pair, Draw, Fintype.card_prod, word_card]
    have h : 0 < Fintype.card K := Fintype.card_pos
    have g := Nat.mul_pos (pow_pos h a) (pow_pos h b)
    exact Nat.mul_pos g g
  have hl := Nat.mul_lt_mul_of_pos_right budget ht
  simp only [← Nat.mul_assoc] at hl
  exact hl.not_ge he

end CST2.MotherTable
#print axioms CST2.MotherTable.anchor_scale
#print axioms CST2.MotherTable.two_anchors
#print axioms CST2.MotherTable.exists_pair
