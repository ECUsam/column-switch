import WireSlot

/-! Gated head and tail queries. The first sheet fixes the exact
agreement set and the scalar error before any sampled weight. The
second table fixes the joint support before any late index. -/
noncomputable section
open Finset CST2.Tensor ColumnSwitch Polynomial
open scoped Classical
namespace RationalSwitch.Wire
open Compose Numeric
set_option maxHeartbeats 2800000
set_option maxRecDepth 6600
variable {B F K I O C : Type} [Field B] [Field F] [Field K] [Algebra B K] [Algebra F K]
  [Fintype F] [Fintype K] {k l c : Bool} (d : HeadCode F K k l) (e : Layout K)

private theorem headData (b : Book B F K I O C l c) (stop : I → Prop)
    (o : O) (p : Sheet B F K l c) (a : Test l) (v : Weight K l)
    (ac : Accept d e b o) (hp : (b.opening o).page = p.page)
    (hf : (b.opening o).form = p.form) (hs : (b.opening o).sample = p.sample)
    (hr : (b.opening o).first = p.first) (ha : (b.opening o).draw = a)
    (hv : (b.opening o).η = v) :
    HeadFacts (trace d e b stop) o a (indices d e p) (errorValue d e p)
      (fun j => coefficient d e p (a j)) v := by
  have readEq : reader e (b.opening o) = reader e p := by
    unfold reader vector
    rw [hr]
  have idx : indices d e (b.opening o) = indices d e p := by
    unfold indices
    rw [hp, hs, readEq]
  have err : errorValue d e (b.opening o) = errorValue d e p := by
    unfold errorValue
    rw [hf, hs, readEq]
  have coeff : coefficient d e (b.opening o) = coefficient d e p := by
    unfold coefficient
    rw [hp, hs, readEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change Head.T l = headMax l + 1
    cases l <;> rfl
  · change (indices d e (b.opening o)).image Fin.val = _
    rw [idx]
  · change (∀ j, (b.opening o).draw j ∈ indices d e (b.opening o)) ↔ _
    rw [ha, idx]
  · intro j
    have mem := ac.opened j
    rw [ha, hp] at mem
    exact at_zero d p.page p.sample (reader e p) mem
  · change errorValue d e (b.opening o) = 0 ↔ _
    rw [err]
  · change errorValue d e (b.opening o) +
        ∑ j, (b.opening o).η j * coefficient d e (b.opening o) ((b.opening o).draw j) = 0 ↔ _
    rw [err, hv, coeff, ha]

variable {Y : Type} (books : Y → Book B F K I O C l c)
    (i : I) (stop : Y → I → Prop) (logs : Y → History I) {Z : Type} [Fintype Z]

theorem headRead (v : Y ≃ Z × Test l × Weight K l) (p : Sheet B F K l c)
    (bound : BoundAt d e books i (.head v p)) (paid : ∀ y, (logs y).authorized i false) :
    Stream.Evidence k l c (runs d e books stop) logs i := by
  have one := fixedAt d e books i _ stop bound (st := .head) rfl
  refine .head one paid (q_size d) v (fun _ => indices d e p) (fun _ _ => errorValue d e p)
    (fun _ a j => coefficient d e p (a j)) ?_
  intro z a w o run key ht
  have h := (bound (v.symm (z,a,w)) o .head key ht).2
  simp only [agree, Equiv.apply_symm_apply] at h
  obtain ⟨hp,hf,hs,hr,ha,hw⟩ := h
  exact headData d e (books (v.symm (z,a,w))) (stop (v.symm (z,a,w))) o p a w ht hp hf hs hr ha hw

theorem tailRead (v : Y ≃ Z × Back c) (p : Second B K c)
    (bound : BoundAt d e books i (.tail v p)) (paid : ∀ y, (logs y).authorized i true) :
    Stream.Evidence k l c (runs d e books stop) logs i := by
  have one := fixedAt d e books i _ stop bound (st := .tail) rfl
  refine .tail one paid v (fun _ => p.joint) ?_
  intro z a o run key ht
  have h := (bound (v.symm (z,a)) o .tail key ht).2
  simp only [agree, Equiv.apply_symm_apply] at h
  obtain ⟨hp,ha⟩ := h
  refine ⟨?_,?_,?_⟩
  · change 1024 + 3 * Numeric.degree c = tailMax c + 1
    cases c <;> rfl
  · change (second e ((books (v.symm (z,a))).opening o)).joint.image Fin.val = _
    rw [hp]
  · change tailOK e ((books (v.symm (z,a))).opening o) ↔ _
    unfold tailOK
    rw [ha,hp]

end RationalSwitch.Wire
