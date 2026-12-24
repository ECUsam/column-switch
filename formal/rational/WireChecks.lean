import WireTrace

/-! Deterministic checks of a parsed opening. The splice reindexes
the last five bits and replaces each coefficient by the transposed
first-table readout. The full weighted equation follows by undoing
the fixed row order at the start of the first nine rounds. -/
noncomputable section
open Finset CST2.Tensor ColumnSwitch Polynomial
open scoped Classical
namespace RationalSwitch.Wire
open Compose Numeric
set_option maxHeartbeats 2800000
set_option maxRecDepth 6600
variable {B F K I O C : Type} [Field B] [Field F] [Field K] [Algebra B K] [Algebra F K]
  [Fintype F] [Fintype K] {k l c : Bool} (d : HeadCode F K k l) (e : Layout K)

theorem splice_truth (s : Sheet B F K l c) (hl : (before e s).linked)
    (h : truth (finalState d e s)) : truth (mid d e s) := by
  have eq (r : Fin 32) : s.h.coeff r.val = (mid d e s).x ((), r) :=
    (congrFun hl r).trans (transpose e s.first s.early s.h s.low (initial d e s) rfl r).symm
  change (mid d e s).v = ∑ j : Word Bool 5 × Unit,
    (mid d e s).w ((), e.digit.symm j.1) * s.h.coeff (e.digit.symm j.1).val at h
  change (mid d e s).v = ∑ j : Unit × Fin 32,
    (mid d e s).w j * (mid d e s).x j
  rw [Fintype.sum_prod_type, Fintype.sum_unique]
  rw [Fintype.sum_prod_type] at h
  simp only [Fintype.sum_unique, eq] at h
  exact h.trans (e.digit.symm.sum_comp
    (fun r => (mid d e s).w ((), r) * (mid d e s).x ((), r)))

theorem expand_truth (s : Sheet B F K l c) (h : truth (initial d e s)) :
    errorValue d e s + ∑ j, s.η j * coefficient d e s (s.draw j) = 0 := by
  have he := equation d s.page s.form s.sample s.draw s.η (vector e s)
  refine he.symm.trans (sub_eq_zero.mpr ?_)
  rw [← e.order.sum_comp]
  simp only [vector, Function.comp_apply, Equiv.symm_apply_apply]
  exact h

theorem checks (b : Book B F K I O C l c) (stop : I → Prop) :
    (trace d e b stop).Checks where
  testedAll _ ha _ := ha
  both o _ := (second e (b.opening o)).subset
  tail _ ha := Accept.tail ha
  terminal o ha := (finish_true (finalState d e (b.opening o)) (b.opening o).late).mpr
    ((end_product _).mpr (Accept.endCheck ha))
  splice o _ hl h := (finish_true (initial d e (b.opening o)) (b.opening o).early).mpr
    (splice_truth d e (b.opening o) hl
      ((begin_true (finalState d e (b.opening o)) (b.opening o).late).mp h))
  expand o _ h := expand_truth d e (b.opening o)
    ((begin_true (initial d e (b.opening o)) (b.opening o).early).mp h)
  anchors o ha ht hc := by
    change Accept d e b o at ha
    change owners d (b.page (b.root o)) (b.anchor (b.root o)) (b.values (b.root o))
      (parentMatrix d e (b.opening o))
    rw [← ha.table, ← ha.anchor]
    exact ⟨ht.1, (read_correct d (b.opening o).form ha.checked _ hc).1⟩
  evaluation o ha hc := (read_correct d (b.opening o).form (Accept.checked ha)
    (parentMatrix d e (b.opening o)) hc).2

end RationalSwitch.Wire
