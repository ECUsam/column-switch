import FuelTree

/-! Exact transparency, with separate cuts for reads and emissions.
Rows retain their time stamp, and the last batch is included even
when the read cap was reached on the preceding transition. -/
open scoped Classical
noncomputable section
namespace CST2.FuelTreeView
open TreeProgram TreeMachine TreeFreeze FuelTree
set_option maxHeartbeats 2100000
set_option maxRecDepth 9600

variable {X H S B D : Type} {t : ℕ} (P : Plan X H S B D t)
    (a b : ℕ) (w : Tape X D t)

theorem exact_count : count (plan P a b) w = min (count P w) a := by
  have cut := FuelTree.cap P a b w
  apply le_antisymm
  · refine le_min ?_ cut
    by_contra! lt
    have kt := lt_of_lt_of_le lt (TreeProgram.cap _ _)
    have ask := (active (plan P a b) w _ kt).mp lt
    rw [same_query P a b w _ (lt_of_lt_of_le lt cut)] at ask
    exact (lt_irrefl _) ((active P w _ kt).mpr ask)
  · by_contra! lt
    have before : count (plan P a b) w < count P w := (lt_min_iff.mp lt).1
    have ka : count (plan P a b) w < a := (lt_min_iff.mp lt).2
    have kt := lt_of_lt_of_le before (TreeProgram.cap _ _)
    have ask := (active P w _ kt).mp before
    rw [← same_query P a b w _ ka] at ask
    exact (lt_irrefl _) ((active (plan P a b) w _ kt).mpr ask)

theorem exact_batch (k : ℕ) (hk : k ≤ a) :
    batch (plan P a b) k (past w k) =
      FuelTreeStamp.stamp (requested P w k)
        ((batch P k (past w k)).take (b-requested P w k)) := by
  unfold batch
  rw [simulate P a b w k hk]
  cases state P k (past w k) with
  | none => simp [FuelTreeStamp.stamp]
  | some _ => rfl

theorem clipped (k : ℕ) (hk : k ≤ a) :
    (machine (plan P a b)).emit k (past w k) =
      ((machine P).emit k (past w k)).take (b-requested P w k) := by
  simp only [machine,exact_batch P a b w k hk,FuelTreeStamp.values,List.map_take]

def rowsUntil (k : ℕ) : List (ℕ × Row S D) :=
  (List.range k).flatMap fun j => ((machine P).emit j (past w j)).map (Prod.mk j)

theorem rows_step (k : ℕ) :
    rowsUntil P w (k+1) = rowsUntil P w k ++ ((machine P).emit k (past w k)).map (Prod.mk k) := by
  simp [rowsUntil,List.range_succ]

theorem rows_length (k : ℕ) : (rowsUntil P w k).length = requested P w k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rows_step,List.length_append,ih,requested_step]
    simp only [machine,List.length_map]

theorem prefix_cut (k : ℕ) (hk : k ≤ a + 1) :
    rowsUntil (plan P a b) w k = (rowsUntil P w k).take b := by
  induction k with
  | zero => simp [rowsUntil]
  | succ k ih =>
    rw [rows_step,rows_step,ih (by omega),List.take_append,rows_length,
      clipped P a b w k (by omega),List.map_take]

theorem exact_rows :
    rows (machine (plan P a b)) w =
      (rowsUntil P w (min (count P w) a + 1)).take b := by
  change rowsUntil (plan P a b) w (count (plan P a b) w + 1) = _
  rw [exact_count]
  exact prefix_cut P a b w _ (Nat.succ_le_succ (min_le_right _ _))

theorem same_rows (ha : count P w ≤ a) (hb : (rows (machine P) w).length ≤ b) :
    rows (machine (plan P a b)) w = rows (machine P) w := by
  rw [exact_rows,min_eq_left ha]
  exact List.take_of_length_le hb

theorem entry (k : ℕ) (hk : k < count (plan P a b) w) (hk' : k < count P w) :
    lines (machine (plan P a b)) w ⟨k,hk⟩ = lines (machine P) w ⟨k,hk'⟩ := by
  have get {p q : Option (Address S × B)} (e : p = q) (hp : p.isSome) (hq : q.isSome) :
      p.get hp = q.get hq := by subst q; rfl
  have kt := lt_of_lt_of_le hk' (TreeProgram.cap P w)
  have ka := lt_of_lt_of_le hk (FuelTree.cap P a b w)
  have h := get (same_query P a b w k ka) ((active _ _ _ kt).mp hk) ((active _ _ _ kt).mp hk')
  exact congrArg (fun p : Address S × B => (⟨p.1,p.2,w.1.2 ⟨k,kt⟩⟩ : Entry S B D)) h

theorem same_lines (ha : count P w ≤ a) :
    List.ofFn (lines (machine (plan P a b)) w) = List.ofFn (lines (machine P) w) := by
  apply List.ext_getElem
  · rw [List.length_ofFn,List.length_ofFn]
    exact (exact_count P a b w).trans (min_eq_left ha)
  · intro k hk hk'
    rw [List.getElem_ofFn,List.getElem_ofFn]
    exact entry P a b w k _ _

theorem exact_lines :
    List.ofFn (lines (machine (plan P a b)) w) = (List.ofFn (lines (machine P) w)).take a := by
  apply List.ext_getElem
  · rw [List.length_ofFn,List.length_take,List.length_ofFn,min_comm]
    exact exact_count P a b w
  · intro k hk hk'
    rw [List.getElem_ofFn,List.getElem_take,List.getElem_ofFn]
    exact entry P a b w k _ _

theorem numbered (k : ℕ) (hk : k ≤ a + 1) :
    TreeSpent.prior (plan P a b) w k =
      (List.range (min b (requested P w k))).map Sum.inr := by
  induction k with
  | zero => simp [TreeSpent.prior,requested]
  | succ k ih =>
    rw [TreeSpent.prior_step,ih (by omega),exact_batch P a b w k (by omega),
      FuelTreeStamp.sequence,List.length_take,requested_step]
    generalize requested P w k = n
    generalize (batch P k (past w k)).length = m
    by_cases h : n ≤ b
    · have eq : min b (n+m) = n + min (b-n) m := by omega
      rw [min_eq_right h,eq,List.range_add,List.map_append,List.range'_eq_map_range]
    · have z : b-n = 0 := by omega
      simp [z,min_eq_left (show b ≤ n by omega),min_eq_left (show b ≤ n+m by omega)]

theorem exact_tags :
    tags (plan P a b) w =
      (List.range (rows (machine (plan P a b)) w).length).map Sum.inr := by
  have n := numbered P a b w (count (plan P a b) w + 1)
    (Nat.succ_le_succ (FuelTree.cap P a b w))
  rw [TreeProgram.rows_length]
  unfold tags
  change TreeSpent.prior _ _ _ = (List.range (TreeSpent.prior _ _ _).length).map Sum.inr
  rw [n,List.length_map,List.length_range]

end CST2.FuelTreeView
#print axioms CST2.FuelTreeView.exact_count
#print axioms CST2.FuelTreeView.exact_batch
#print axioms CST2.FuelTreeView.clipped
#print axioms CST2.FuelTreeView.rows_step
#print axioms CST2.FuelTreeView.rows_length
#print axioms CST2.FuelTreeView.prefix_cut
#print axioms CST2.FuelTreeView.exact_rows
#print axioms CST2.FuelTreeView.same_rows
#print axioms CST2.FuelTreeView.entry
#print axioms CST2.FuelTreeView.same_lines
#print axioms CST2.FuelTreeView.exact_lines
#print axioms CST2.FuelTreeView.numbered
#print axioms CST2.FuelTreeView.exact_tags
