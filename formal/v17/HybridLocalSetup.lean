import LimbWords
import SetupUnion
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic

/-!
Appendix D.3, the indexed setup overflows. The first 64 bytes fit in
one 168-byte rate block. For each tap one word supplies the row index.
Every remaining 32-bit word supplies a trial on the low 31 bits.
The bound on a row uses the product law of its limb trial words only.
It does not use independence between rows.
-/
open Finset
open scoped Classical
noncomputable section
namespace CST2.HybridLocalSetup
open ProductAverage
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

def words : ℕ := 3 * (168 / 4)
def tries (d : ℕ) := words - d
def rejects (d : ℕ) := tries d + 1 - 2*d
def setupCalls : ℕ := 1 + 3*(32768 + 8192)
def fee (d : ℕ) : ℚ := (((tries d).choose (rejects d)) : ℚ) / 16^(rejects d)
def pLong : ℚ := 32768 * fee 19 + 8192 * fee 15

theorem calls : setupCalls = 122881 := by decide

theorem capacity :
    41 + 10 + 13 = 64 ∧ 64 + 1 ≤ 168 ∧ words = 126 ∧
    tries 19 = 107 ∧ rejects 19 = 70 ∧ tries 15 = 111 ∧ rejects 15 = 82 := by
  decide +kernel

theorem rejection (p : ℕ) (hp : p = 2013265921 ∨ p = 2130706433) :
    0 < p ∧ p ≤ 2^31 ∧
    0 < (((2^31 - p : ℕ) : ℚ) / 2^31) ∧
    (((2^31 - p : ℕ) : ℚ) / 2^31) < 1/16 ∧ 16*(2^31-p) < 2^31 := by
  rcases hp with rfl | rfl <;> decide +kernel

theorem overflow : pLong < 1/2^169 := by
  unfold pLong fee
  rw [Nat.choose_eq_factorial_div_factorial (show rejects 19 ≤ tries 19 by decide),
      Nat.choose_eq_factorial_div_factorial (show rejects 15 ≤ tries 15 by decide)]
  decide +kernel

abbrev Word := Fin (2^32)

def refused (p : ℕ) : Finset Word := univ.filter fun x => p ≤ x.val % 2^31

theorem masked (p : ℕ) (hp : p = 2013265921 ∨ p = 2130706433) (x : Word) :
    x ∈ refused p ↔
    (LimbWords.masked (show 31 ≤ 32 by decide) (rejection p hp).1
      (rejection p hp).2.1).read x = none := by
  rw [LimbWords.masked_read]
  simp only [refused, mem_filter, mem_univ, true_and]
  split
  · rename_i h
    exact iff_of_false (not_le_of_gt h) (by simp)
  · rename_i h
    exact iff_of_true (le_of_not_gt h) rfl

/-- The discarded high bit contributes exactly two possible choices. -/
theorem small (p : ℕ) (hp : p = 2013265921 ∨ p = 2130706433) :
    16 * (refused p).card ≤ Fintype.card Word := by
  let e := LimbWords.splitBits (show 31 ≤ 32 by decide)
  let encode : refused p → Fin (2^(32-31)) × Fin (2^31-p) :=
    fun x => ((e x.val).1, ⟨(e x.val).2.val-p, by
      have h : p ≤ (e x.val).2.val := (mem_filter.mp x.property).2
      have t := (e x.val).2.isLt
      omega⟩)
  have hi : Function.Injective encode := by
    intro x y h
    apply Subtype.ext
    apply e.injective
    have first := congrArg Prod.fst h
    refine Prod.ext first (Fin.ext ?_)
    have hx : p ≤ (e x.val).2.val := (mem_filter.mp x.property).2
    have hy : p ≤ (e y.val).2.val := (mem_filter.mp y.property).2
    have ht : (e x.val).2.val-p = (e y.val).2.val-p :=
      congrArg Fin.val (congrArg Prod.snd h)
    omega
  have h := Fintype.card_le_of_injective encode hi
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  rw [Fintype.card_fin]
  have := (rejection p hp).2.2.2.2
  omega

def selected {h : ℕ} (s : Finset (Fin h)) (R : Finset Word) (w : Fin h → Word) : Prop :=
  ∀ i ∈ s, w i ∈ R

/-- Project onto the selected rejected slots and their complement.
Every ordered tuple occurs at most once in this encoding. -/
theorem subset_count {h : ℕ} (s : Finset (Fin h)) (R : Finset Word) :
    (univ.filter (selected s R)).card ≤
      R.card ^ s.card * Fintype.card Word ^ (h-s.card) := by
  let A := univ.filter (selected s R)
  let encode : A → (s → R) × (↥(sᶜ : Finset (Fin h)) → Word) := fun w =>
    (fun i => ⟨w.val i, (mem_filter.mp w.property).2 i i.property⟩, fun i => w.val i)
  have hi : Function.Injective encode := by
    intro x y hxy
    apply Subtype.ext
    funext i
    by_cases his : i ∈ s
    · exact congrArg Subtype.val (congrFun (congrArg Prod.fst hxy) ⟨i,his⟩)
    · exact congrFun (congrArg Prod.snd hxy) ⟨i,mem_compl.mpr his⟩
  have hc := Fintype.card_le_of_injective encode hi
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_coe, Fintype.card_coe, Fintype.card_coe, card_compl, Fintype.card_fin h] at hc
  exact hc

theorem subset_prob {h : ℕ} (s : Finset (Fin h)) (p : ℕ)
    (hp : p = 2013265921 ∨ p = 2130706433) :
    prob (selected s (refused p)) ≤ 1/16^s.card := by
  have hc : s.card ≤ h := by simpa using card_le_univ s
  have hn : 0 < (Fintype.card (Fin h → Word) : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold prob
  rw [div_le_div_iff₀ hn (pow_pos (by decide +kernel) _), one_mul, mul_comm,
    ← Nat.cast_ofNat (n := 16) (R := ℚ), ← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_le]
  refine le_trans (Nat.mul_le_mul_left _ (subset_count s (refused p))) ?_
  rw [← Nat.mul_assoc, ← Nat.mul_pow, Fintype.card_fun, Fintype.card_fin h]
  refine le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (small p hp) _)) ?_
  rw [← Nat.pow_add, Nat.add_sub_of_le hc]

/-- Failure means fewer than the 2d accepted limbs required for d taps. -/
def fail (p d : ℕ) (w : Fin (tries d) → Word) : Prop :=
  (univ.filter (fun i => w i ∉ refused p)).card < 2*d

theorem row (p d : ℕ) (hp : p = 2013265921 ∨ p = 2130706433) :
    prob (fail p d) ≤ fee d := by
  let x : Fin (tries d) → Word := fun _ => 0
  let P (s : Finset (Fin (tries d))) (w : Fin (tries d) → Word) :=
    ∀ i ∈ s, w i ∈ refused p
  let sets := powersetCard (rejects d) (univ : Finset (Fin (tries d)))
  rw [StreamUnion.prob_eq _ x]
  refine le_trans (b := Filtration.avg ⊤ (fun y => ∑ s ∈ sets, Filtration.ind (P s) y) x) ?_ ?_
  · apply Filtration.avg_mono
    intro w _
    apply GateCharge.indicator_union
    intro hw
    let bad := univ.filter (fun i => w i ∈ refused p)
    have hc : rejects d ≤ bad.card := by
      have z := card_filter_add_card_filter_not (s := univ) (fun i => w i ∈ refused p)
      rw [card_univ, Fintype.card_fin] at z
      unfold fail at hw
      unfold rejects bad
      omega
    obtain ⟨s,hs,he⟩ := exists_subset_card_eq hc
    exact ⟨s, mem_powersetCard.mpr ⟨subset_univ _, he⟩,
      fun i hi => (mem_filter.mp (hs hi)).2⟩
  · rw [GateCharge.avg_sum]
    refine le_trans (b := ∑ _s ∈ sets, (1:ℚ)/16^rejects d) (sum_le_sum ?_) ?_
    · intro s hs
      rw [← StreamUnion.prob_eq, ← (mem_powersetCard.mp hs).2]
      exact subset_prob s p hp
    · rw [sum_const, nsmul_eq_mul, show sets = _ from rfl, card_powersetCard,
        card_univ, Fintype.card_fin, ← mul_div_assoc, mul_one]
      rfl

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

/-- Only the marginal law of each row of trial words is needed. Index
words are left out. The coupling must expose fresh uniform trial words
even where the implementation interleaves them with index words. -/
structure Rows (Ω : Type) [Fintype Ω] (n d : ℕ) where
  tape : Fin n → Ω → Fin (tries d) → Word
  uniform : ∀ i (A : (Fin (tries d) → Word) → Prop),
    prob (fun w => A (tape i w)) = prob A

def anyLong {n d : ℕ} (p : ℕ) (rows : Rows Ω n d) (w : Ω) : Prop :=
  ∃ i, fail p d (rows.tape i w)

theorem batch {n d : ℕ} (p : ℕ) (hp : p = 2013265921 ∨ p = 2130706433)
    (rows : Rows Ω n d) :
    prob (anyLong p rows) ≤ n * fee d := by
  apply SetupUnion.group (fun i w => fail p d (rows.tape i w))
  intro i
  rw [rows.uniform i (fail p d)]
  exact row p d hp

theorem certified (p : ℕ) (hp : p = 2013265921 ∨ p = 2130706433)
    (first : Rows Ω 32768 19) (second : Rows Ω 8192 15) :
    prob (fun w => anyLong p first w ∨ anyLong p second w) < 1/2^169 := by
  have h := StreamUnion.cover_three (fun w => anyLong p first w ∨ anyLong p second w)
    (anyLong p first) (anyLong p second) (fun _ => False) (Classical.arbitrary Ω)
    (fun _ hw => hw.imp_right Or.inl)
  have z : prob (fun _ : Ω => False) = 0 := by simp [prob]
  rw [z, add_zero] at h
  apply h.trans_lt
  have b := add_le_add (batch p hp first) (batch p hp second)
  rw [Nat.cast_ofNat, Nat.cast_ofNat] at b
  exact b.trans_lt overflow

end CST2.HybridLocalSetup
#print axioms CST2.HybridLocalSetup.calls
#print axioms CST2.HybridLocalSetup.capacity
#print axioms CST2.HybridLocalSetup.rejection
#print axioms CST2.HybridLocalSetup.overflow
#print axioms CST2.HybridLocalSetup.masked
#print axioms CST2.HybridLocalSetup.small
#print axioms CST2.HybridLocalSetup.subset_count
#print axioms CST2.HybridLocalSetup.subset_prob
#print axioms CST2.HybridLocalSetup.row
#print axioms CST2.HybridLocalSetup.batch
#print axioms CST2.HybridLocalSetup.certified
