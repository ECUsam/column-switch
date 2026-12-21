import FlowInsert

/-! A finite edit script for the returned list. A builder handles the
general seed-dependent case. A serializer for a seed-indexed record
only has to round-trip at its own seed and reject other seeds. -/
open scoped Classical
noncomputable section
namespace CST2.FlowBatch
open FlowSupplyLog FlowSupplyReplay FlowInsert TensorProfile GeneratedSetup FlowNeedBase
set_option maxHeartbeats 4200000
set_option maxRecDepth 19600

variable {F L H S B U J A C R : Type} {a b p : ℕ} {u : Family}
    [Field F] [Fintype F] [Field L] [Algebra F L] [Fintype L] [Fintype C]
    (d : OpeningFile.Format U A S B R F L C a b p u)

inductive Edit (old : List A) (Q : Supply J) : List A → Prop
  | copy {xs} (sub : xs ⊆ old) : Edit old Q xs
  | reject (i : A) (bad : ∀ x, d.unpack i x = none) : Edit old Q [i]
  | sealed (i : A) (x : World F u) (packet : FlowEmit.Packet Q S B R F L C a b p u x)
      (roundtrip : d.unpack i x = some (FlowEmit.emit packet))
      (other : ∀ y, y ≠ x → d.unpack i y = none) : Edit old Q [i]
  | build (i : A)
      (make : ∀ x, Option (FlowEmit.Packet Q S B R F L C a b p u x))
      (roundtrip : ∀ x, (make x).map FlowEmit.emit = d.unpack i x) : Edit old Q [i]
  | append {xs ys} (left : Edit old Q xs) (right : Edit old Q ys) : Edit old Q (xs ++ ys)
  | select {xs ys} (use : Edit old Q xs) (sub : ys ⊆ xs) : Edit old Q ys

variable {old : List A} {q : Supply J}

theorem origin {xs} (ed : Edit d old q xs) : ∀ i ∈ xs, i ∉ old → Made d q i := by
  induction ed with
  | copy sub => exact fun _ hi hn => (hn (sub hi)).elim
  | reject i bad =>
    intro j hj _ x
    obtain rfl := List.mem_singleton.mp hj
    exact ⟨none,(bad x).symm⟩
  | sealed i x pkt same other =>
    intro j hj _ y
    obtain rfl := List.mem_singleton.mp hj
    by_cases eq : y = x
    · subst y
      exact ⟨some pkt,same.symm⟩
    · exact ⟨none,(other y eq).symm⟩
  | build i make same =>
    intro j hj _ x
    obtain rfl := List.mem_singleton.mp hj
    exact ⟨make x,same x⟩
  | append _ _ l r =>
    intro i hi
    exact (List.mem_append.mp hi).elim (l i) (r i)
  | select _ sub ih => exact fun i hi => ih i (sub hi)

theorem exact_edits (z : U) : Edit d old q (d.items z) ↔ Inserted d old z q := by
  refine ⟨origin d,?_⟩
  unfold Inserted
  generalize d.items z = xs
  induction xs with
  | nil => exact fun _ => .copy (List.nil_subset _)
  | cons i xs ih =>
    intro built
    have one : Edit d old q [i] := by
      by_cases h : i ∈ old
      · exact .copy (by simpa using h)
      · choose make eq using built i (by simp) h
        exact .build i make eq
    exact .append one (ih fun j hj => built j (List.mem_cons_of_mem i hj))

variable [DecidableEq J] {Y : J → Type} (M : FreshOrder.Machine Y H)
    (s : H) (f : H → U) (t : ℕ) (Q : Book Y H → Supply J)

theorem compile (start : d.items (f s) = [])
    (emit : ∀ n < t, ∀ h L, Reach M s n h L → ∀ k, M.pick h = some k → ∀ y : Y k,
      (L k = none ∨ ∃ first, L k = some (first,y)) →
      ¬ d.items (f (M.step h k y)) ⊆ d.items (f h) →
      Edit d (d.items (f h)) (Q (record L k h y)) (d.items (f (M.step h k y)))) :
    Writes M s f d t Q where
  initial := reuse d (by rw [start])
  put := by
    intro n lt h L reach k pick y ok
    by_cases sub : d.items (f (M.step h k y)) ⊆ d.items (f h)
    · exact reuse d sub
    · exact origin d (emit n lt h L reach k pick y ok sub)

end CST2.FlowBatch
#print axioms CST2.FlowBatch.origin
#print axioms CST2.FlowBatch.exact_edits
#print axioms CST2.FlowBatch.compile
