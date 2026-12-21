import HybridRawWire
import HybridFreeze
import Mathlib.Data.Finset.Sort

/-!
A common log for tree freezing and for the work count. Project the
chronological list onto the first occurrences of all inputs except
recognized work completions. This produces the rows indexed by Fin M.
Once the rows are labeled, the tree parser's exclusion tests already
suffice for uniqueness of the work keys. No separate stopping fee is
charged for work links.
-/

open scoped Classical
noncomputable section
namespace CST2.HybridRawFreeze
open HybridRaw HybridFreeze
set_option maxHeartbeats 550000

variable {S B V : Type} {m : ℕ} {f : Layout S B} {C : S × B → S}
    {l : List (S × B)} {L : Log V B S m}

/-- The projected rows are exactly the other distinct inputs,
in strictly increasing order of their first use. -/
structure Rows (f : Layout S B) (C : S × B → S) (l : List (S × B))
    (raw : Fin m → S × B) : Prop where
  domain : ∀ x, x ∈ others f C l ↔ ∃ i, raw i = x
  order : StrictMono (fun i => l.idxOf (raw i))

theorem enumerate (f : Layout S B) (C : S × B → S) (l : List (S × B)) :
    ∃ raw : Fin (M f C l) → S × B, Rows f C l raw := by
  let ts := (others f C l).image l.idxOf
  have hi : Set.InjOn l.idxOf ↑(others f C l) := by
    intro x hx y _ he
    exact (List.idxOf_inj ((mem_others f C).mp hx).1).mp he
  have hc : ts.card = M f C l := Finset.card_image_iff.mpr hi
  let e := ts.orderIsoOfFin hc
  have inv (i : Fin (M f C l)) :
      ∃ x ∈ others f C l, l.idxOf x = (e i).val :=
    Finset.mem_image.mp (e i).property
  choose raw hr hx using inv
  refine ⟨raw, ?_, ?_⟩
  · intro x
    constructor
    · intro hx'
      obtain ⟨i, eq⟩ := e.surjective ⟨l.idxOf x, Finset.mem_image_of_mem _ hx'⟩
      refine ⟨i, hi (hr i) hx' ?_⟩
      dsimp only
      rw [hx, eq]
    · rintro ⟨i, rfl⟩
      exact hr i
  · intro i j hij
    change l.idxOf (raw i) < l.idxOf (raw j)
    rw [hx, hx]
    exact e.strictMono hij

theorem size {raw : Fin m → S × B} (rows : Rows f C l raw) : M f C l = m := by
  have hi : Function.Injective raw := by
    intro i j h
    exact rows.order.injective (congrArg l.idxOf h)
  have eq : others f C l = Finset.univ.image raw := by
    ext x
    simp only [rows.domain,Finset.mem_image,Finset.mem_univ,true_and]
  rw [M,eq,Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin]

theorem lift_earlier {x : S × B} {n : ℕ}
    (h : x ∈ others f C (l.take n)) : x ∈ others f C l := by
  obtain ⟨hin, hn⟩ := (mem_others f C).mp h
  have eq := frozen f C (l.drop n) hin
  rw [List.take_append_drop] at eq
  exact (mem_others f C).mpr ⟨List.mem_of_mem_take hin, fun hh => hn (eq.mp hh)⟩

/-- A work start must be tagged as a link by the frame decoder. Other
links are permitted. All earlier state exclusions follow from the same
frame-based no-hit event as the tree proof. -/
theorem clear (rows : Rows f L.compress l L.raw) (parsed : Parsed L)
    (ok : Clean L) (work : ∀ i, First f (L.raw i) → link (L.frame i)) :
    Clear f L.compress l := by
  intro x hx fx bad
  obtain ⟨i, rfl⟩ := (rows.domain x).mp
    ((mem_others f L.compress).mpr ⟨hx, first_not_final f L.compress fx⟩)
  obtain ⟨z, hz, he⟩ := Finset.mem_image.mp bad
  obtain ⟨j, rfl⟩ := (rows.domain z).mp (lift_earlier hz)
  obtain ⟨mem, _⟩ := (mem_others f L.compress).mp hz
  have lt : j < i := rows.order.lt_iff_lt.mp
    ((List.mem_take_iff_idxOf_lt (List.mem_of_mem_take mem)).mp mem)
  have wi := work i fx
  by_cases fz : First f (L.raw j)
  · rw [reserve,ite_eq_left fz] at he
    exact separate ok lt (work j fz) wi he.symm
  · rw [reserve,ite_eq_right fz] at he
    by_cases unused : L.frame j = .unused
    · exact unused_stays_unused ok unused lt wi he.symm
    · exact (lt_asymm lt) (link_before parsed ok wi he.symm unused)

/-- A single stopping history for both counts. -/
theorem paired (rows : Rows f L.compress l L.raw) (parsed : Parsed L)
    (ok : Clean L) (work : ∀ i, First f (L.raw i) → link (L.frame i)) :
    D f L.compress l = (completed f L.compress l).card ∧
    D f L.compress l ≤ m ∧ m + D f L.compress l = l.toFinset.card := by
  refine ⟨D_eq_completed f L.compress (clear rows parsed ok work), ?_⟩
  have le := D_le_M f L.compress l
  have eq := count_raw f L.compress l
  rw [size rows] at le eq
  exact ⟨le, eq⟩

open HybridRawWire

/-- Byte-level work key recovery from the very same frame exclusions. -/
theorem recover_work {iv : Digest} {log : List Raw} {A : Log V Block Digest m}
    (rows : Rows (layout iv) A.compress log A.raw) (parsed : Parsed A)
    (ok : Clean A) (work : ∀ i, First (layout iv) (A.raw i) → link (A.frame i))
    {y : Raw} (hy : y ∈ finals (layout iv) A.compress log) :
    ∃! w, (iv, start w) ∈ log ∧ arrival log (iv, start w) < arrival log y ∧
      (A.compress (iv, start w),endBlock) = y :=
  recover iv A.compress log (clear rows parsed ok work) hy

end CST2.HybridRawFreeze
