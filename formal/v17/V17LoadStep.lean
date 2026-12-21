import V17LoadRows

/-! Deleting one message from each possible position gives the 
largest-class recurrence without integrating a binomial law. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.V17Load
set_option maxHeartbeats 2300000

variable {I M H : Type} (A : I → M → H) (R : Finset M) (i : I)

def layer (x : M) := R.filter fun z => A i z = A i x

def height : ℕ := R.sup fun x => (layer A R i x).card

theorem layer_le (x : M) : (layer A R i x).card ≤ height A R i := by
  by_cases h : (layer A R i x).Nonempty
  · obtain ⟨y,hy⟩ := h
    obtain ⟨hR,he⟩ := mem_filter.mp hy
    have eq : layer A R i x = layer A R i y := by
      unfold layer
      rw [he]
    rw [eq]
    exact le_sup (f:=fun z => (layer A R i z).card) hR
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    exact Nat.zero_le _

theorem positive (h : R.Nonempty) : 1 ≤ height A R i := by
  obtain ⟨x,hx⟩ := h
  refine le_trans ?_ (layer_le A R i x)
  exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩

theorem single (hn : ¬collision A R i) : height A R i ≤ 1 := by
  apply Finset.sup_le_iff.mpr
  intro x _
  apply card_le_one.mpr
  intro y hy z hz
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hy
  obtain ⟨h₃,h₄⟩ := mem_filter.mp hz
  exact of_not_not fun ne => hn ⟨y,h₁,z,h₃,ne,h₂.trans h₄.symm⟩

theorem loss (x y : M) :
    (layer A R i x).card ≤ height A (R.erase y) i +
      if y ∈ layer A R i x then 1 else 0 := by
  have del : (layer A R i x).erase y = layer A (R.erase y) i x := by
    ext z
    simp [layer,and_assoc]
  apply le_trans _ (Nat.add_le_add_right (layer_le A (R.erase y) i x) _)
  rw [← del]
  split
  · rename_i h
    exact (card_erase_add_one h).symm.le
  · rename_i h
    rw [erase_eq_of_notMem h,add_zero]

theorem sum_loss (h : R.Nonempty) :
    R.card * height A R i ≤ (∑ y ∈ R, height A (R.erase y) i) + height A R i := by
  obtain ⟨x,_,eq⟩ := exists_mem_eq_sup R h (fun x => (layer A R i x).card)
  have twice := sum_le_sum (s:=R) (fun y _ => loss A R i x y)
  have hcount : R.filter (fun y => y ∈ layer A R i x) = layer A R i x := by
    ext z
    simp [layer]
  rw [sum_const,smul_eq_mul,sum_add_distrib,← sum_filter,hcount,sum_const,smul_eq_mul,mul_one]
    at twice
  unfold height
  rw [eq]
  exact twice

theorem one (h : 2 ≤ R.card) :
    (R.card-1) * height A R i + 1 ≤ (∑ y ∈ R, height A (R.erase y) i) +
      if collision A R i then 1 else 0 := by
  split
  · have t := sum_loss A R i (card_pos.mp (by omega))
    conv_lhs at t => lhs; rw [← Nat.sub_add_cancel (show 1 ≤ R.card by omega)]
    rw [add_mul, one_mul] at t
    exact Nat.add_le_add_right (Nat.le_of_add_le_add_right t) _
  · rename_i hn
    have b := sum_le_sum (s:=R) (f:=fun _ => (1:ℕ))
      (g:=fun y => height A (R.erase y) i) (fun y hy =>
        positive A _ i (card_pos.mp (by rw [card_erase_of_mem hy]; omega)))
    rw [sum_const,smul_eq_mul,mul_one] at b
    have small := Nat.mul_le_mul_left (R.card-1) (single A R i hn)
    rw [mul_one] at small
    omega

variable [Fintype I]

theorem total (h : 2 ≤ R.card) :
    (R.card-1) * (∑ i, height A R i) + Fintype.card I ≤
      (∑ y ∈ R, ∑ i, height A (R.erase y) i) + (rows A R).card := by
  have t := sum_le_sum (s:=univ) (fun i _ => one A R i h)
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,smul_eq_mul,mul_one,
    sum_add_distrib, sum_comm,← sum_filter,sum_const,smul_eq_mul,mul_one] at t
  exact t

end CST2.V17Load
