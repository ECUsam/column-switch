import GeneratedBridge

/-! Direct probabilities over the generated public matrices and over
finite rejection tapes. Completion may be stopped adaptively. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.GeneratedRates
open GeneratedSetup TensorProfile ProductAverage
set_option maxHeartbeats 3000000
set_option maxRecDepth 10800

def unit (A : Type) : A ≃ A × Unit where
  toFun a := (a,())
  invFun a := a.1
  left_inv _ := rfl
  right_inv _ := rfl

variable (F : Type) [Field F] [Fintype F] [DecidableEq F] (p : ℕ) [CharP F p]
    (hp : GeneratedSetup.Prime p) (q : Fintype.card F = p^2)

def bad (u : Family) (w : World F u) :=
  ¬Lists (tables u (unit (World F u))) p u w

include hp q in
theorem swift : prob (bad F p .swift) ≤ 3/(2:ℚ)^165 :=
  GeneratedSetup.lists hp q .swift (unit (World F .swift))

include hp q in
theorem dense : prob (bad F p .dense) ≤ 3/(2:ℚ)^164 :=
  GeneratedSetup.lists hp q .dense (unit (World F .dense))

include hp q in
theorem stopped {W : Type} [Fintype W] [Nonempty W]
    (u : Family) (P : LimbProduct.Schedule W (World F u)) (n : ℕ) :
    prob (fun v : Fin n → W => ∃ k, ∃ hk : k ≤ n, ∃ x,
      LimbSampling.run k (LimbProduct.program P) (LimbCutoff.take hk v) = some x ∧
        bad F p u x) ≤ (profile u p).setup :=
  (LimbCutoff.any_prefix P _ (bad F p u) (fun _ h => h)).trans
    (GeneratedSetup.lists hp q u (unit (World F u)))

end CST2.GeneratedRates
#print axioms CST2.GeneratedRates.swift
#print axioms CST2.GeneratedRates.dense
#print axioms CST2.GeneratedRates.stopped
