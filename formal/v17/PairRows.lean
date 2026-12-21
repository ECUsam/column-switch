import DenseRows
import CodeJohnson

/-! Convert the scalar zero condition into a pairwise hit cap by
subtracting distinct messages. This closes the same scalar interface
for the Swift and Block parameters. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.PairRows
open CodeProject
set_option maxHeartbeats 1200000

variable {F : Type} [Field F] [Fintype F] {n k Z T L : ℕ}

theorem scalar (A : Fin n → Fin k → F) (hz : DenseRows.zeroCap A Z)
    (hZ : Z < T) (cut : n*(T-Z) < L*(T^2-n*Z)) :
    CodeProject.scalarList A T L := by
  intro y
  refine CodeJohnson.johnson _ (hits A (fun _ => True) y) (Fintype.card_fin n)
    (fun _ hx => mem_candidates.mp hx) ?_ hZ cut
  intro x _ z _ hne
  refine le_trans (card_le_card ?_) (hz (x-z) (sub_ne_zero.mpr hne))
  intro i hi
  obtain ⟨hx,hz'⟩ := mem_inter.mp hi
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  change DenseRows.generator A (x-z) i = 0
  rw [map_sub,Pi.sub_apply,sub_eq_zero]
  exact (mem_hits.mp hx).2.trans (mem_hits.mp hz').2.symm

theorem block (A : Fin 262144 → Fin 32768 → F) (hz : DenseRows.zeroCap A 36929) :
    CodeProject.scalarList A 98424 2455 :=
  scalar A hz (by decide +kernel) (by decide +kernel)

theorem swift_head (A : Fin 65536 → Fin 16384 → F) (hz : DenseRows.zeroCap A 19456) :
    CodeProject.scalarList A 35714 2530 :=
  scalar A hz (by decide +kernel) (by decide +kernel)

theorem swift_middle (A : Fin 32768 → Fin 2048 → F) (hz : DenseRows.zeroCap A 2432) :
    CodeProject.scalarList A 8932 2530 :=
  scalar A hz (by decide +kernel) (by decide +kernel)

theorem swift_last (A : Fin 8192 → Fin 256 → F) (hz : DenseRows.zeroCap A 304) :
    CodeProject.scalarList A 1580 2530 :=
  scalar A hz (by decide +kernel) (by decide +kernel)

end CST2.PairRows
#print axioms CST2.PairRows.scalar
#print axioms CST2.PairRows.block
#print axioms CST2.PairRows.swift_head
#print axioms CST2.PairRows.swift_middle
#print axioms CST2.PairRows.swift_last
