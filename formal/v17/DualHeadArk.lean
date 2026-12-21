import HybridArkBridge

/-! The matrix visible at a particular registration is a puncturing
of the 65,536 point domain in any fixed coordinate order. -/
namespace CST2.DualHeadArk
open Tensor
set_option maxHeartbeats 2800000
set_option maxRecDepth 8000

theorem limit {F I : Type} [Field F] [Fintype F] [Fintype I]
    {p : ℕ} [CharP F p] (hp : p = 2013265921 ∨ p = 2130706433)
    (e : Fin 16384 ≃ Word Bool 14) (slot : I ↪ Fin 65536) :
    ListBound F (HybridDKT.matrix F hp e slot) 30920 162578044189 :=
  HybridDKT.list_on_slots (HybridArkBridge.finite hp) (by decide +kernel)
    e (HybridDKT.points F hp) slot

end CST2.DualHeadArk
