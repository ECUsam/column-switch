import FreshKey

/-! Appendix B.2. A key is charged at its first read in log order.
The decision procedure may repeat keys, stop early or query a descendant
before its ancestors. A failure witnessed after the run may choose any
opening and any key, provided it is covered by the common local test.
There is no conditioning on the choice of the witnessing opening. -/
open Finset Function
open scoped Classical
noncomputable section
namespace CST2.FreshOrder
open ProductAverage

variable {K : Type} [DecidableEq K] {Y : K → Type} {S : Type}

/-- State includes the public log. A read may reveal just the requested
part of a stream, but all reads of a given key use the same coordinate. -/
structure Machine (Y : K → Type) (S : Type) where
  pick : S → Option K
  step : S → (k : K) → Y k → S

/-- State immediately before the first read of k. -/
def first (M : Machine Y S) (k : K) (w : ∀ i, Y i) : ℕ → S → Option S
  | 0, _ => none
  | n+1, s =>
    match M.pick s with
    | none => none
    | some j => if j = k then some s else first M k w n (M.step s j (w j))

/-- The distinct keys used by the whole adaptive run. -/
def keys (M : Machine Y S) (w : ∀ i, Y i) : ℕ → S → Finset K
  | 0, _ => ∅
  | n+1, s =>
    match M.pick s with
    | none => ∅
    | some j => insert j (keys M w n (M.step s j (w j)))

theorem first_update (M : Machine Y S) (k : K) (w : ∀ i, Y i)
    (y : Y k) (n : ℕ) (s : S) :
    first M k (update w k y) n s = first M k w n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    cases he : M.pick s with
    | none => simp [first, he]
    | some j =>
      by_cases hj : j = k
      · simp [first, he, hj]
      · simp [first, he, hj, ih]

theorem mem_keys (M : Machine Y S) (k : K) (w : ∀ i, Y i) (n : ℕ) (s : S) :
    k ∈ keys M w n s ↔ ∃ x, first M k w n s = some x := by
  induction n generalizing s with
  | zero => simp [keys,first]
  | succ n ih =>
    cases he : M.pick s with
    | none => simp [keys, first, he]
    | some j =>
      by_cases hj : j = k
      · simp [keys, first, he, hj]
      · simp [keys, first, he, hj, Ne.symm hj, ih]

theorem eligible (M : Machine Y S) (k : K) (w : ∀ i, Y i) (y : Y k) (n : ℕ) (s : S) :
    k ∈ keys M (update w k y) n s ↔ k ∈ keys M w n s := by
  simp only [mem_keys, first_update]

theorem distinct_le (M : Machine Y S) (w : ∀ i, Y i) (n : ℕ) (s : S) :
    (keys M w n s).card ≤ n := by
  induction n generalizing s with
  | zero => simp [keys]
  | succ n ih =>
    cases he : M.pick s with
    | none => simp [keys, he]
    | some j =>
      simp only [keys, he]
      exact (card_insert_le _ _).trans (Nat.succ_le_succ (ih _))

/-- Private completion may consult any other coordinate, including those
that have not actually been queried. Repeated reads share their answers. -/
abbrev Others (Y : K → Type) (k : K) := (i : {i // i ≠ k}) → Y i.val

def others (k : K) (w : ∀ i, Y i) : Others Y k := fun i => w i.val

theorem others_update (k : K) (w : ∀ i, Y i) (y : Y k) :
    others k (update w k y) = others k w := by
  funext i
  exact update_of_ne i.property _ _

def due (M : Machine Y S) (n : ℕ) (s : S)
    (fee : (k : K) → S → Others Y k → ℚ) (w : ∀ i, Y i) (k : K) : ℚ :=
  (first M k w n s).elim 0 (fun x => fee k x (others k w))

variable [Fintype K] [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]

/-- Each first-use charge can cover arbitrarily many later openings.
The local test may use the completed history and the fresh coordinate.
It must be the same test for all continuations of that key. -/
theorem charge {U : Type} (M : Machine Y S) (n : ℕ) (s : S)
    (B : (∀ i, Y i) → U → Prop)
    (test : (k : K) → S → Others Y k → Y k → Prop)
    (fee : (k : K) → S → Others Y k → ℚ)
    (cover : ∀ w u, B w u → ∃ k x,
      first M k w n s = some x ∧ test k x (others k w) (w k))
    (localFee : ∀ w k x, first M k w n s = some x →
      prob (test k x (others k w)) ≤ fee k x (others k w)) :
    prob (fun w => ∃ u, B w u) ≤
      (∑ w, ∑ k ∈ keys M w n s, due M n s fee w k) / Fintype.card (∀ i, Y i) := by
  have he (w : ∀ i, Y i) : keys M w n s =
      univ.filter (fun k => k ∈ keys M w n s) := by ext; simp
  have hf (w : ∀ i, Y i) :
      (∑ k ∈ keys M w n s, due M n s fee w k) =
        ∑ k, @ite ℚ (k ∈ keys M w n s) (Classical.propDecidable _) (due M n s fee w k) 0 := by
    conv_lhs => rw [he w, sum_filter]
    refine sum_congr rfl (fun k _ => ?_)
    by_cases h : k ∈ keys M w n s <;> simp [h]
  simp_rw [hf]
  refine FreshKey.charge (fun w => ∃ u, B w u) (fun w k => k ∈ keys M w n s)
    (fun w k => ∃ x, first M k w n s = some x ∧ test k x (others k w) (w k))
    (due M n s fee) ?_ (fun w k y => eligible M k w y n s) ?_
  · rintro w ⟨u,hu⟩
    obtain ⟨k,x,hx,ht⟩ := cover w u hu
    exact ⟨k,(mem_keys M k w n s).mpr ⟨x,hx⟩,x,hx,ht⟩
  · intro w k hk
    obtain ⟨x,hx⟩ := (mem_keys M k w n s).mp hk
    simpa [due,first_update,hx,others_update] using localFee w k x hx

theorem flat {U : Type} (M : Machine Y S) (n : ℕ) (s : S)
    (B : (∀ i, Y i) → U → Prop)
    (test : (k : K) → S → Others Y k → Y k → Prop)
    (rate : ℚ) (hr : 0 ≤ rate)
    (cover : ∀ w u, B w u → ∃ k x,
      first M k w n s = some x ∧ test k x (others k w) (w k))
    (localFee : ∀ w k x, first M k w n s = some x →
      prob (test k x (others k w)) ≤ rate) :
    prob (fun w => ∃ u, B w u) ≤ n * rate := by
  refine (charge M n s B test (fun _ _ _ => rate) cover localFee).trans ?_
  apply (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr
  rw [mul_comm]
  calc
    _ ≤ ∑ _w : ∀ i, Y i, (n:ℚ)*rate := by
      refine sum_le_sum fun w _ => ?_
      calc
        _ ≤ ∑ _k ∈ keys M w n s, rate := by
          refine sum_le_sum fun k hk => ?_
          obtain ⟨x,hx⟩ := (mem_keys M k w n s).mp hk
          simp [due,hx]
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (distinct_le M w n s)) hr
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

end CST2.FreshOrder
#print axioms CST2.FreshOrder.first_update
#print axioms CST2.FreshOrder.mem_keys
#print axioms CST2.FreshOrder.eligible
#print axioms CST2.FreshOrder.distinct_le
#print axioms CST2.FreshOrder.others_update
#print axioms CST2.FreshOrder.charge
#print axioms CST2.FreshOrder.flat
