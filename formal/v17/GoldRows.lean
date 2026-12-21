import GoldBits
import GoldPhysical

/-! Goldilocks p79. The two setup inputs are now the scalar zero
cap and the uniform score bound for triples of distinct messages.
The matching exchanges the two physical outputs of a gate. The score
is summed over output addresses, so every actual gate is counted twice. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.GoldRows
open GoldGap GoldTriple GoldBits GoldPhysical CodeProject
set_option maxHeartbeats 3500000
set_option maxRecDepth 6700

variable {I X F : Type} [DecidableEq I] (word : X → I → F) (side : I ≃ I)

def flags (i : I) (x y : X) : Mask :=
  (decide (word x i = word y i),decide (word x (side i) = word y (side i)))

def score (i : I) (x y z : X) :=
  cost (flags word side i x y) (flags word side i x z) (flags word side i y z)

theorem localLaw (s : Finset X) (hit : X → Finset I)
    (hc : ∀ x ∈ s, ∀ y ∈ s, ∀ i, i ∈ hit x → i ∈ hit y → word x i = word y i)
    (i : I) (x : X) (hx : x ∈ s) (y : X) (hy : y ∈ s) (z : X) (hz : z ∈ s) :
    forced (mask hit i (side i) x) (mask hit i (side i) y) (mask hit i (side i) z) ≤
      score word side i x y z := by
  let b := mask hit i (side i)
  let t := fun x y => ((b x).1 && (b y).1, (b x).2 && (b y).2)
  have h (x) (hx : x ∈ s) (y) (hy : y ∈ s) : extended (t x y) (flags word side i x y) := by
    simp only [extended,t,b,mask,flags,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨fun h => hc x hx y hy _ h.1 h.2,fun h => hc x hx y hy _ h.1 h.2⟩
  change forced (b x) (b y) (b z) ≤ _
  have e : forced (b x) (b y) (b z) = cost (t x y) (t x z) (t y z) := by
    simp only [forced,cost,t,double,single,both,fresh,Bool.and_assoc]
    rfl
  rw [e]
  exact mono (h x hx y hy) (h x hx z hz) (h y hy z hz)

omit [DecidableEq I] in
theorem rotate (i : I) (x y z : X) :
    score word side i x y z = score word side i y z x := by
  have sw (u v : X) : flags word side i u v = flags word side i v u := by
    simp only [flags,@eq_comm F (word u i) (word v i),@eq_comm F (word u (side i)) (word v (side i))]
  unfold score
  rw [sw y x,sw z x]
  exact (cycle _ _ _).trans (cycle _ _ _)

variable [Fintype I]

omit [DecidableEq I] in
theorem repeated (hn : Fintype.card I = 262144) (x y : X)
    (hp : (univ.filter fun i => word x i = word y i).card ≤ 37785) :
    ∑ i, score word side i x x y ≤ n*rep := by
  let b (i : I) := ind (decide (word x i = word y i))
  have h (i : I) : score word side i x x y ≤ D/3+(D/3+1)*(b i + b (side i)) := by
    have e : flags word side i x x = (true,true) := by simp [flags]
    rw [score,e]
    exact twice _ _
  have he : (∑ i, b i) ≤ Z := by
    simp only [b,ind,decide_eq_true_eq,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact le_trans (Nat.cast_le.mpr hp) (by decide +kernel)
  have hs := sum_le_sum (s:=univ) fun i _ => h i
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,hn,← mul_sum,sum_add_distrib,
    Equiv.sum_comp side b] at hs
  refine le_trans hs (le_trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (add_le_add he he) (show 0 ≤ D/3+1 by decide +kernel))) ?_)
  decide +kernel

omit [DecidableEq I] in
theorem prices (hn : Fintype.card I = 262144)
    (hp : ∀ x y, x ≠ y → (univ.filter fun i => word x i = word y i).card ≤ 37785)
    (hu : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → ∑ i, score word side i x y z ≤ n*U)
    (x y z : X) : ∑ i, score word side i x y z ≤ n * price x y z := by
  by_cases e : x=y
  · subst y
    by_cases k : x=z
    · subst z
      have h (i : I) : score word side i x x x = D := by
        have ht : flags word side i x x = (true,true) := by simp [flags]
        rw [score,ht,diagonal]
      simp only [h,sum_const,nsmul_eq_mul,card_univ,hn,price,ite_true]
      decide +kernel
    · rw [price,ite_eq_left rfl,ite_eq_right k]
      exact repeated word side hn x z (hp x z k)
  by_cases k : z=x
  · subst z
    rw [price,ite_eq_right e,ite_eq_left rfl]
    simp_rw [rotate word side _ x y x,rotate word side _ y x x]
    exact repeated word side hn x y (hp x y e)
  by_cases l : z=y
  · subst z
    rw [price,ite_eq_right e,ite_eq_right k,ite_eq_left rfl]
    simp_rw [rotate word side _ x y y]
    exact repeated word side hn y x (hp y x k)
  rw [price,ite_eq_right e,ite_eq_right k,ite_eq_right l]
  exact hu x y z e (Ne.symm k) (Ne.symm l)

theorem p79 {J : Type} [Fintype J] [Field F] [Fintype F] (A : I → J → F)
    (hn : Fintype.card I = 262144)
    (hz : ∀ u : J → F, u ≠ 0 → (univ.filter fun i => encode A u i = 0).card ≤ 37785)
    (hu : ∀ x y z : J → F, x ≠ y → x ≠ z → y ≠ z →
      ∑ i, score (encode A) side i x y z ≤ n*U) : scalarList A 99514 220000 := by
  refine GoldBits.scalar A hn hz side (score (encode A) side) (prices _ _ hn ?_ hu)
    (localLaw _ _)
  intro x y h
  have he := hz (x-y) (sub_ne_zero.mpr h)
  refine le_trans (card_le_card ?_) he
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  simp only [encode,Pi.sub_apply,smul_sub,sum_sub_distrib,sub_eq_zero]
  exact (mem_filter.mp hi).2

end CST2.GoldRows
#print axioms CST2.GoldRows.localLaw
#print axioms CST2.GoldRows.rotate
#print axioms CST2.GoldRows.repeated
#print axioms CST2.GoldRows.prices
#print axioms CST2.GoldRows.p79
