import V17IndexCount
import V17IndexPairs

/-! Fixed-size union and summation over message counts. The event
is allowed to choose a witness after seeing all rows. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.V17Index
open V16Lists V17Load ProductAverage
set_option maxHeartbeats 2400000

def tilt (a : Sheet) : ℚ := a.t1000/1000
def survival (a : Sheet) : ℚ := rho a + (1-rho a)*tilt a

def cost (a : Sheet) (l h : ℕ) := survival a ^ (h*a.d) / tilt a ^ (a.k*l)

theorem price {a : Sheet} (ha : Ready a) {l : ℕ} (hl : 0 < l) (hm : l+1 ≤ J a)
    (hh : a.z*l ≤ a.n) :
    (a.n.choose (a.z*l) : ℚ) *
    (((l+1).choose 2 : ℚ)^(a.z*l) * cost a l (a.z*l)) ≤ (1/2^165:ℚ)^l := by
  have ht : 0 < tilt a := by
    have h := ha.truncation.2.2.1
    unfold tilt
    positivity
  have hu : tilt a ≤ 1 := by
    unfold tilt
    rw [div_le_iff₀ (by decide : (0:ℚ) < 1000),one_mul]
    exact_mod_cast ha.truncation.2.2.2.le
  have hr : 0 ≤ rho a := by unfold rho; positivity
  have hs : 0 ≤ survival a := by
    rw [survival,show rho a + (1-rho a)*tilt a = (1-tilt a)*rho a + tilt a by ring]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu) hr) ht.le
  rw [← mul_assoc,cost,← mul_div_assoc]
  apply (div_le_iff₀ (by positivity : (0:ℚ) < tilt a ^ (a.k*l))).mpr
  refine le_trans (mul_le_mul_of_nonneg_right (count ha hl hm hh) (pow_nonneg hs _)) ?_
  rw [Nat.mul_comm (a.z*l) a.d,pow_mul (survival a) a.d,← mul_pow]
  change indexBase a ^ (a.z*l) ≤ _
  rw [pow_mul,pow_mul (tilt a) a.k, ← mul_pow]
  have hi : 0 ≤ indexBase a := mul_nonneg (by positivity) (pow_nonneg hs _)
  apply pow_le_pow_left₀ (pow_nonneg hi a.z)
  rw [one_div,inv_mul_eq_div]
  exact ha.index

theorem series (n : ℕ) : ∑ i ∈ range n, (1/2^165:ℚ)^(i+1) ≤ 1/2^164 := by
  let q : ℚ := 1/2^165
  change ∑ i ∈ range n, q^(i+1) ≤ _
  induction n with
  | zero => rw [sum_range_zero]; decide +kernel
  | succ n ih =>
    rw [sum_range_succ']
    simp_rw [pow_succ q (_+1)]
    rw [← sum_mul]
    exact (add_le_add_left (mul_le_mul_of_nonneg_right ih (by decide +kernel : 0 ≤ q)) _).trans
      (by decide +kernel)

variable {B M H : Type} [Fintype B] [Nonempty B] {a : Sheet}
    (A : B → Fin a.n → M → H)

def bad (a : Sheet) (A : B → Fin a.n → M → H) (l : ℕ) (w : B) : Prop :=
  ∃ R : Finset M, R.card = l+1 ∧ a.z*l < (rows (A w) R).card

def Fixed (a : Sheet) (A : B → Fin a.n → M → H) : Prop :=
  ∀ (l : ℕ), 0 < l → l+1 ≤ J a → ∀ (S : Finset (Fin a.n)), S.card = a.z*l →
    ∀ p : S → Edge l, prob (fun w => assigned (A w) S p) ≤ cost a l S.card

theorem size (ha : Ready a) (f : Fixed a A) {l : ℕ} (hl : 0 < l) (hm : l+1 ≤ J a) :
    prob (bad a A l) ≤ (1/2^165:ℚ)^l := by
  have hh : a.z*l ≤ a.n := by
    have h : l ≤ a.n/a.z := Nat.le_of_succ_le_succ hm
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le ha.truncation.1).mp h
  let witnesses (S : Finset (Fin a.n)) (w : B) := ∃ p : S → Edge l, assigned (A w) S p
  refine (V16Races.family (powersetCard (a.z*l) univ) (bad a A l) witnesses
    (((l+1).choose 2 : ℚ)^(a.z*l) * cost a l (a.z*l)) ?_ ?_).trans ?_
  · rintro w ⟨R,hR,hr⟩
    obtain ⟨S,hS⟩ := powersetCard_nonempty.mpr hr.le
    obtain ⟨hs,he⟩ := mem_powersetCard.mp hS
    exact ⟨S,mem_powersetCard.mpr ⟨subset_univ _,he⟩,label (A w) S hR hs⟩
  · intro S hs
    have he := (mem_powersetCard.mp hs).2
    have h := V16Races.family (univ : Finset (S → Edge l)) (witnesses S)
        (fun p w => assigned (A w) S p) (cost a l S.card)
        (fun _ ⟨p,hp⟩ => ⟨p,mem_univ _,hp⟩) (fun p _ => f l hl hm S he p)
    rw [card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_coe,card_powersetCard,
      card_univ,Fintype.card_fin,he,Nat.cast_pow] at h
    exact h
  · rw [card_powersetCard,card_univ,Fintype.card_fin]
    exact price ha hl hm hh

end CST2.V17Index
