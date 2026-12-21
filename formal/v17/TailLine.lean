import TailRows
import TailCluster
import CodeRank

/-! Obtain the line profile from the actual linear code. For plane
groups, line sparsity discharges the rank-one class size obligation
whenever the class is contained in an affine line. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.TailLine
open CodeProject CodeRank TailGroup TailScore
set_option maxHeartbeats 1900000

variable {I J F : Type} [Field F]

def collinear (F : Type) [Field F] {J : Type} (g : Finset (J → F)) : Prop :=
  ∃ u v : J → F, v ≠ 0 ∧ ∀ x ∈ g, ∃ t : F, x = u + t • v

variable [Fintype J] {D : I → J → F} {g S : Finset (J → F)} {b Z : ℕ}

theorem affine (D : I → J → F) (i : I) (u v : J → F) (t : F) :
    encode D (u + t • v) i = encode D u i + t * encode D v i := by
  simp only [encode,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,sum_add_distrib,mul_sum]
  apply congrArg (fun z => (∑ j, D i j * u j) + z)
  exact sum_congr rfl fun j _ => mul_left_comm _ _ _

variable [Fintype I]

theorem profile (hz : scalarZeros D Z) (y : I → F)
    (hb : g.card = b) (hl : collinear F g) :
    Nonempty (TailScore.Profile (hits D (fun _ => True) y) g 0 0 (b-1) Z) := by
  obtain ⟨u,v,hv,inside⟩ := hl
  refine TailRows.line (zeros D v) hb (hz v hv) ?_
  intro i hi
  have nonzero : encode D v i ≠ 0 := fun h => hi (mem_zeros.mpr h)
  apply Finset.card_le_one.mpr
  intro x hx z hz'
  obtain ⟨a,rfl⟩ := inside x (mem_filter.mp hx).1
  obtain ⟨c,rfl⟩ := inside z (mem_filter.mp hz').1
  have h := (mem_hits.mp (mem_filter.mp hx).2).2.trans
    (mem_hits.mp (mem_filter.mp hz').2).2.symm
  rw [affine,affine] at h
  have eq : a = c := mul_right_cancel₀ nonzero (add_left_cancel h)
  rw [eq]

omit [Fintype J] [Fintype I] in
theorem thin_class (hit : (J → F) → Finset I) (i : I) (sub : g ⊆ S)
    (hs : sparse (collinear F) b S)
    (line : collinear F (g.filter fun x => i ∈ hit x)) :
    TailScore.load hit g i < b := by
  by_contra! big
  obtain ⟨B,hB,eq⟩ := exists_subset_card_eq big
  obtain ⟨u,v,hv,inside⟩ := line
  exact hs B (fun _ hx => sub (mem_filter.mp (hB hx)).1) eq
    ⟨u,v,hv,fun x hx => inside x (hB hx)⟩

end CST2.TailLine
#print axioms CST2.TailLine.affine
#print axioms CST2.TailLine.profile
#print axioms CST2.TailLine.thin_class
