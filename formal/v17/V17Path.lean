import V17PathMass
import V17PathCount
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Markov prices one labelled prefix, uniformly over all its centers.
Counting the possible labels cancels the multiplicity of a fixed-size
prefix. Counting the positive prefix lengths cancels the factor n. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.V17Path
open ProductAverage
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000

theorem union_price {I W : Type} (A : Finset I) (f : I → Finset W) (s : Finset W)
    {N D Q : ℕ} (hc : A.card ≤ N) (hn : 0 < N)
    (cover : ∀ w ∈ s, ∃ i ∈ A, w ∈ f i)
    (price : ∀ i ∈ A, (f i).card * (N * D) ≤ Q) : s.card * D ≤ Q := by
  have hb : s ⊆ A.biUnion f := fun w hw => mem_biUnion.mpr (cover w hw)
  apply Nat.le_of_mul_le_mul_left _ hn
  calc
    N * (s.card * D) = s.card * (N * D) := by ac_rfl
    _ ≤ (∑ i ∈ A, (f i).card) * (N * D) :=
      Nat.mul_le_mul_right _ ((card_le_card hb).trans card_biUnion_le)
    _ = ∑ i ∈ A, (f i).card * (N * D) := sum_mul ..
    _ ≤ ∑ _i ∈ A, Q := sum_le_sum price
    _ ≤ N * Q := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ hc

variable {n m : ℕ} {S B Y : Type} [Fintype B] [Nonempty B] [Fintype Y]
    (next : S → Fin n → Fin m → B → Y → S)
    (Z : S → Fin n → Fin m → B → Y → ℝ)
    (s : S) {c : ℝ}

def cost (c : ℝ) (l : List (Step n m)) :=
  (c*m)^l.length * n.choose l.length * n * 2^160

def costly (c : ℝ) (v : ℕ) (l : List (Step n m)) : Finset (Fin n → B) :=
  univ.filter fun w => l.length = v ∧ (l.map Prod.fst).Nodup ∧
    ∃ y, cost c l < product next Z w y s l

def level (c : ℝ) (v : ℕ) : Finset (Fin n → B) :=
  (paths n m v).biUnion (costly next Z s c v)

variable (hc : 0 < c) (hn : 0 < n) (hm : 0 < m)
    (hz : ∀ s i j b y, 0 ≤ Z s i j b y)
    (row : ∀ s i j, ∑ b, ∑ y, Z s i j b y ≤ c * Fintype.card B)

include hc hz row

theorem markov (v : ℕ) (l : List (Step n m)) :
    (costly next Z s c v l).card * (n.choose v * m^v * (n * 2^160)) ≤
      Fintype.card (Fin n → B) := by
  let A := costly next Z s c v l
  by_cases hA : A.Nonempty
  · obtain ⟨w,hw⟩ := hA
    obtain ⟨rfl,hd,_⟩ := (mem_filter.mp hw).2
    have h : (A.card:ℝ) * cost c l ≤ c^l.length * Fintype.card (Fin n → B) := by
      calc
        _ = ∑ _w ∈ A, cost c l := by rw [sum_const,nsmul_eq_mul]
        _ ≤ ∑ w ∈ A, mass next Z w s l := by
          refine sum_le_sum fun u hu => ?_
          obtain ⟨y,hy⟩ := (mem_filter.mp hu).2.2.2
          exact hy.le.trans (dominates next Z hz u s l y)
        _ ≤ ∑ w, mass next Z w s l := sum_le_sum_of_subset_of_nonneg
          (subset_univ _) (fun u _ _ => positive_mass next Z hz u s l)
        _ ≤ _ := expectation next Z hz row s l hd
    have h' : (A.card:ℝ) * (n.choose l.length * (m:ℝ)^l.length * ((n:ℝ) * 2^160)) ≤
        Fintype.card (Fin n → B) := by
      apply le_of_mul_le_mul_left _ (pow_pos hc l.length)
      refine le_trans (le_of_eq ?_) h
      unfold cost
      rw [mul_pow]
      ring
    apply (Nat.cast_le (α:=ℝ)).mp
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact h'
  · have he : costly next Z s c v l = ∅ := not_nonempty_iff_eq_empty.mp hA
    rw [he,card_empty,zero_mul]
    exact Nat.zero_le _

include hm

theorem layer (i : Fin n) :
    (level next Z s c (i.val+1)).card * (n * 2^160) ≤ Fintype.card (Fin n → B) := by
  apply union_price (paths n m (i.val+1)) (costly next Z s c (i.val+1)) _ (count ..)
  · exact Nat.mul_pos (Nat.choose_pos i.isLt) (Nat.pow_pos hm)
  · exact fun _ hw => mem_biUnion.mp hw
  · exact fun l _ => markov next Z s hc hz row _ l

include hn

theorem simultaneous :
    prob (fun w => ¬ Good next Z s c w) ≤ 1/2^160 := by
  have h : (univ.filter (fun w => ¬ Good next Z s c w)).card * 2^160 ≤
      Fintype.card (Fin n → B) := by
    apply union_price univ (fun i : Fin n => level next Z s c (i.val+1)) _
      (by rw [card_univ,Fintype.card_fin]) hn _ (fun i _ => layer next Z s hc hm hz row i)
    intro w hw
    have fail := (mem_filter.mp hw).2
    unfold Good at fail
    push Not at fail
    obtain ⟨l,hd,hs,y,hy⟩ := fail
    have len : l.length ≤ n := by
      have h' := card_le_univ (l.map Prod.fst).toFinset
      rwa [List.toFinset_card_of_nodup hd,List.length_map,Fintype.card_fin] at h'
    have pos : 0 < l.length := by
      by_contra! hl
      have he := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
      subst l
      simp only [product,List.length_nil,pow_zero,Nat.choose_zero_right,Nat.cast_one,
        one_mul] at hy
      have hh : (1:ℝ) ≤ (n:ℝ) * 2^160 :=
        one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hn)
          (one_le_pow₀ (by norm_num))
      exact (not_lt_of_ge hh) hy
    refine ⟨⟨l.length-1,by omega⟩,mem_univ _,?_⟩
    simp only [Nat.sub_add_cancel pos]
    exact mem_biUnion.mpr ⟨l,belongs l hd hs,mem_filter.mpr ⟨mem_univ _,rfl,hd,y,hy⟩⟩
  rw [prob,div_le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos) (by positivity),one_mul]
  have he := (Nat.cast_le (α:=ℚ)).mpr h
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at he
  have eq : @Finset.filter _ (fun w => ¬ Good next Z s c w)
      (fun _ => Classical.propDecidable _) univ =
      (univ.filter (fun w => ¬ Good next Z s c w)) := by
    ext w
    simp
  rw [eq]
  exact he

end CST2.V17Path
