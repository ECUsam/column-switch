import V17InstancesDef
import V17PathSort

/-! Order the positive hit counts and transport sums without charging
any fee on a skipped row. Nonnegative fees allow one final upper bound. -/
open Finset Real
open scoped Classical
noncomputable section
namespace CST2.V17Order
open V17Path
set_option maxHeartbeats 1800000
set_option maxRecDepth 7600

variable {n m : ℕ} {k : Fin n → ℕ} {l : List (Step n m)}

structure Order (k : Fin n → ℕ) (l : List (Step n m)) : Prop where
  dup : (l.map Prod.fst).Nodup
  sort : l.Pairwise before
  used : ∀ i, i ∈ l.map Prod.fst ↔ 0 < k i
  count : ∀ x ∈ l, x.2.val + 1 = k x.1

def idx (hn : 0 < n) (l : List (Step n m)) (i : ℕ) : Fin n :=
  if h : i < l.length then l[i].1 else ⟨0,hn⟩

def frac (hn : 0 < n) (k : Fin n → ℕ) (l : List (Step n m)) (i : ℕ) : ℝ :=
  (k (idx hn l i):ℝ) / m

variable (hn : 0 < n) (h : Order k l)

theorem get (i : ℕ) (hi : i < l.length) : idx hn l i = l[i].1 := by
  rw [idx,dite_eq_left hi]

include h
theorem len : l.length ≤ n := by
  have z := card_le_univ (l.map Prod.fst).toFinset
  rwa [List.toFinset_card_of_nodup h.dup,List.length_map,Fintype.card_fin] at z

theorem label (i : ℕ) (hi : i < l.length) :
    frac hn k l i = ((l[i].2.val:ℝ)+1) / m := by
  rw [frac,get hn i hi,← h.count _ (List.getElem_mem hi),Nat.cast_add,Nat.cast_one]

theorem mass (hm : 0 < m) (i : ℕ) (hi : i < l.length) :
    0 < frac hn k l i ∧ frac hn k l i ≤ 1 := by
  rw [label hn h i hi]
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast l[i].2.isLt)⟩

theorem decreasing (i : ℕ) (hi : i+1 < l.length) :
    frac hn k l (i+1) ≤ frac hn k l i := by
  have hi' : i < l.length := by omega
  have q := (List.pairwise_iff_getElem.mp h.sort i (i+1) hi' hi (by omega)).1
  rw [label hn h _ hi,label hn h _ hi']
  exact div_le_div_of_nonneg_right
    (add_le_add_left (Nat.cast_le.mpr (show l[i+1].2.val ≤ l[i].2.val from q)) _) (by positivity)

theorem reindex (f : Fin n → ℝ) :
    ∑ i ∈ range l.length, f (idx hn l i) = ∑ j ∈ univ.filter (fun j => 0 < k j), f j := by
  refine sum_bij (fun i _ => idx hn l i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    rw [get hn _ (mem_range.mp hi)]
    exact mem_filter.mpr ⟨mem_univ _,(h.used _).mp (List.mem_map_of_mem (List.getElem_mem _))⟩
  · intro i hi j hj eq
    have hi' : i < (l.map Prod.fst).length := by simpa using mem_range.mp hi
    have hj' : j < (l.map Prod.fst).length := by simpa using mem_range.mp hj
    have eq' : (l.map Prod.fst)[i] = (l.map Prod.fst)[j] := by
      rw [List.getElem_map,List.getElem_map]
      rwa [get hn _ (mem_range.mp hi),get hn _ (mem_range.mp hj)] at eq
    exact h.dup.getElem_inj_iff.mp eq'
  · intro j hj
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp ((h.used j).mpr (mem_filter.mp hj).2)
    rw [List.getElem_map] at he
    have hi' : i < l.length := by simpa using hi
    exact ⟨i,mem_range.mpr hi',by rw [get hn i hi']; exact he⟩

theorem all :
    ∑ i ∈ range l.length, frac hn k l i = ∑ j, (k j:ℝ)/m := by
  rw [show frac hn k l = fun i => (k (idx hn l i):ℝ)/m from rfl,
    reindex hn h (fun j => (k j:ℝ)/m),sum_filter]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : 0 < k j
  · rw [ite_eq_left hj]
  simp [Nat.eq_zero_of_not_pos hj]

theorem fee (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ range l.length, f (idx hn l i) ≤ ∑ j, f j := by
  rw [reindex hn h]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => hf i)

end CST2.V17Order
