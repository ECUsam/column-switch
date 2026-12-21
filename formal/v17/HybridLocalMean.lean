import HybridLocalWire

/-!
Derive the expectation used for the communication table from the marginal
hit probabilities of prefixes. No independence across tables is needed.
-/
namespace CST2.HybridLocalMean
open Finset MotherWire HybridLocalWire
variable {Ω : Type} [Fintype Ω] {t : Table}

/-- The per-prefix marginal of sampling with replacement. It is an explicit
input to this calculation and does not assert any hash behaviour. -/
def PrefixLaw (μ : Ω → ℚ) (q : Ω → Queries t) : Prop :=
  ∀ j ≤ t.depth, ∀ x ∈ range (2^j),
    ∑ v, μ v * (if x ∈ occupied (q v) j then (1:ℚ) else 0) = hit t.draws j

theorem count_prefixes (q : Queries t) (j : ℕ) :
    ((occupied q j).card : ℚ) =
      ∑ x ∈ range (2^j), if x ∈ occupied q j then (1:ℚ) else 0 := by
  rw [← sum_subset (occupied_range q j) (by
    intro x _ hx
    exact ite_eq_right hx)]
  rw [sum_congr rfl (fun x hx => ite_eq_left hx)]
  simp

theorem mean_nodes (μ : Ω → ℚ) (q : Ω → Queries t) (law : PrefixLaw μ q)
    (j : ℕ) (hj : j ≤ t.depth) :
    ∑ v, μ v * ((occupied (q v) j).card : ℚ) = nodes t.draws j := by
  simp_rw [count_prefixes, mul_sum]
  rw [sum_comm, sum_congr rfl (law j hj)]
  simp [nodes, nsmul_eq_mul]

theorem mean_parents (μ : Ω → ℚ) (q : Ω → Queries t) (law : PrefixLaw μ q)
    (h : ℕ) (hh : h ≤ t.depth) :
    ∑ v, μ v * (∑ j ∈ range h, ((occupied (q v) j).card : ℚ)) = internal t.draws h := by
  induction h with
  | zero => simp [internal]
  | succ h ih =>
    simp_rw [sum_range_succ, mul_add, sum_add_distrib]
    have lt := Nat.le_of_succ_le hh
    rw [ih lt, mean_nodes μ q law h lt, internal]

/-- Expected bytes including the minimal sibling proof, with duplicate
positions counted only once even when they are sampled more than once. -/
theorem mean_tree (μ : Ω → ℚ) (hμ : ∑ v, μ v = 1)
    (q : Ω → Queries t) (law : PrefixLaw μ q) :
    ∑ v, μ v * (treeBytes (q v) : ℚ) = meanTree t := by
  calc
    _ = ∑ v, ((t.width:ℚ) * (μ v * ((occupied (q v) t.depth).card : ℚ))
        + 32 * (μ v + μ v * (∑ j ∈ range t.depth, ((occupied (q v) j).card : ℚ))
          - μ v * ((occupied (q v) t.depth).card : ℚ))) := by
      apply sum_congr rfl
      intro v _
      have ht := congrArg (Nat.cast : ℕ → ℚ) (frontier_total (q v) t.depth)
      simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_one] at ht
      simp only [treeBytes, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]
      rw [eq_sub_of_add_eq ht]
      ring
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, sum_add_distrib,
        mean_nodes μ q law t.depth le_rfl, hμ, mean_parents μ q law t.depth le_rfl]
      rfl

theorem mean_list (μ : Ω → ℚ) (hμ : ∑ v, μ v = 1)
    (q : Ω → (u : Table) → Queries u) (tables : List Table)
    (law : ∀ u ∈ tables, PrefixLaw μ (fun v => q v u)) :
    ∑ v, μ v * (((tables.map (fun u => treeBytes (q v u))).sum : ℕ) : ℚ) =
      (tables.map meanTree).sum := by
  induction tables with
  | nil => simp
  | cons a l ih =>
    simp only [List.forall_mem_cons] at law
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, mul_add, sum_add_distrib]
    rw [mean_tree μ hμ (fun v => q v a) law.1, ih law.2]

theorem expected (r : HybridLocal.Profile) (μ : Ω → ℚ) (hμ : ∑ v, μ v = 1)
    (q : Ω → (u : Table) → Queries u)
    (law : ∀ u ∈ (layout r).tables, PrefixLaw μ (fun v => q v u)) :
    (∑ v, μ v * (wire (layout r) 2 (q v) : ℚ)) / 1024 = meanKiB r := by
  simp only [wire, Nat.cast_add, mul_add, sum_add_distrib]
  rw [← sum_mul, hμ, one_mul, mean_list μ hμ q _ law]
  rfl

/-- The resulting interval, in thousandths of a KiB, is independent of
any dependence between the three tables or their prefix events. -/
theorem certified (r : HybridLocal.Profile) (μ : Ω → ℚ) (hμ : ∑ v, μ v = 1)
    (q : Ω → (u : Table) → Queries u)
    (law : ∀ u ∈ (layout r).tables, PrefixLaw μ (fun v => q v u)) :
    let x := (∑ v, μ v * (wire (layout r) 2 (q v) : ℚ)) / 1024
    lower r < 1000 * x ∧ 1000 * x < (lower r : ℚ) + 1 := by
  rw [expected r μ hμ q law]
  exact intervals r

end CST2.HybridLocalMean
#print axioms CST2.HybridLocalMean.count_prefixes
#print axioms CST2.HybridLocalMean.mean_nodes
#print axioms CST2.HybridLocalMean.mean_parents
#print axioms CST2.HybridLocalMean.mean_tree
#print axioms CST2.HybridLocalMean.mean_list
#print axioms CST2.HybridLocalMean.expected
#print axioms CST2.HybridLocalMean.certified
