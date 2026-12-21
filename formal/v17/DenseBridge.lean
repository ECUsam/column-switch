import DenseRows
import CodeSimultaneous
import CodeHead

/-! The two packed field sizes both permit a single observation
separating the entire proposed list. For each of the three Dense16
tables, the same pair of scalar setup properties suffices for all
interleaves and all masks. -/
open scoped Classical
noncomputable section
namespace CST2.DenseBridge
open Tensor CodeRank CodeSimultaneous DenseRows
set_option maxHeartbeats 3000000
set_option maxRecDepth 6700

variable {F : Type} [Field F] [Fintype F]
  (K C : Type) [Field K] [Algebra F K] [Fintype K] [Fintype C]

theorem head_bounds (A : Fin 65536 → Fin 16384 → F)
    (hq : Fintype.card F = 2013265921^2 ∨ Fintype.card F = 2130706433^2)
    (hz : scalarZeros A 18432) (hd : scoreCap A 39936) :
    bounds A (C → K) 18432 32318 2530 :=
  CodeSimultaneous.extension K C hz (DenseRows.head A hz hd) (bears hq).1.2

theorem middle_bounds (A : Fin 32768 → Fin 2048 → F)
    (hq : Fintype.card F = 2013265921^2 ∨ Fintype.card F = 2130706433^2)
    (hz : scalarZeros A 2432) (hd : scoreCap A 5120) :
    bounds A (C → K) 2432 7800 2530 :=
  CodeSimultaneous.extension K C hz (DenseRows.middle A hz hd) (bears hq).1.2

theorem last_bounds (A : Fin 8192 → Fin 256 → F)
    (hq : Fintype.card F = 2013265921^2 ∨ Fintype.card F = 2130706433^2)
    (hz : scalarZeros A 304) (hd : scoreCap A 640) :
    bounds A (C → K) 304 1362 2530 :=
  CodeSimultaneous.extension K C hz (DenseRows.last A hz hd) (bears hq).1.2

theorem setup {a b : ℕ} (o : PathOpening.Transcript F K C a b)
    (A : Fin 65536 → Fin 16384 → F)
    (hq : Fintype.card F = 2013265921^2 ∨ Fintype.card F = 2130706433^2)
    (hz : scalarZeros A 18432) (hd : scoreCap A 39936)
    (ht : o.T = 32318) (hl : o.L = 2530)
    (i : Fin o.visible ↪ Fin 65536)
    (transform : (Fin 16384 → F) →ₗ[F] (Word Bool b → F)) (hs : Function.Surjective transform)
    (columns : ∀ j, o.D j = transform (A (i j))) : PathOpening.setupOK o := by
  refine CodeHead.setupOK o A ?_ ?_ i transform hs columns
  · rw [ht,hl]
    exact CodeBridge.list_bound (DenseRows.head A hz hd)
  · rw [hl]
    exact (bears hq).1.1

end CST2.DenseBridge
#print axioms CST2.DenseBridge.head_bounds
#print axioms CST2.DenseBridge.middle_bounds
#print axioms CST2.DenseBridge.last_bounds
#print axioms CST2.DenseBridge.setup
