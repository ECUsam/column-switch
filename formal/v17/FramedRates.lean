import StreamPaper

/-! Setup failure over the very same simulated executions as the
joint count. A prefix may be selected after seeing the entire graph.
No gate ledger or accepted opening is needed for this probability. -/
open scoped Classical
noncomputable section
namespace CST2.FramedRates
open ConcreteTrace FramedKey StreamFramed PermPath TreeMachine
open JointSpace JointProgram TensorProfile GeneratedSetup ProductAverage
set_option maxHeartbeats 4400000
set_option maxRecDepth 13500

variable {F H S B U K : Type} {t : ℕ} {l : Label}
    [Field F] [Fintype F] [DecidableEq F] [Nonempty U] [DecidableEq K]
    (p : ℕ) [CharP F p] (hp : GeneratedSetup.Prime p) (q : Fintype.card F = p^2)
    (u : Family)
    (plan : TreeProgram.Plan (Private (World F u)) H S B digest t)
    (c : Other (Private (World F u)) digest t → Query U)
    (ht : t ≤ 2^128) (owner : Address l t → K)
    [Fintype (Index K t)]
    [∀ j, Fintype (Cells plan c ht owner j)]
    [∀ j, Nonempty (Cells plan c ht owner j)]

include hp q in
theorem bound {W : Type} [Fintype W] [Nonempty W] {n m : ℕ}
    (addr : Fin n ↪ Address l t) (e : PadKey.Block ≃ (Fin m → W))
    (P : LimbProduct.Schedule W (World F u)) :
    prob (fun w : executions (Cells plan c ht owner) =>
      ∃ x, SamplerRead.Parsed addr e P (JointProgram.edges plan c ht owner w) x ∧
        GeneratedRates.bad F p u x) ≤ (profile u p).setup := by
  let f := SamplerRead.pick owner addr e plan c ht P
  refine le_trans (ExposureAssembly.mono ?_) (GeneratedBridge.rate p hp q u f)
  rintro w ⟨x, hx, bad⟩ good
  exact bad (SamplerRead.lists u p f w x (SamplerRead.read owner addr e plan c ht P w x hx) good)

section
variable (tree : TreeProgram.Plan (Private (World F .dense)) H S B digest t)
    (run : Other (Private (World F .dense)) digest t → Query U)
    [∀ j, Fintype (Cells tree run ht owner j)]
    [∀ j, Nonempty (Cells tree run ht owner j)]

include hp in
theorem dense (k : Key) (decode : Fin p × Fin p ≃ F) :
    prob (fun w : executions (Cells tree run ht owner) =>
      ∃ x, SamplerRead.Parsed (JointSelect.addr l t k) KeyWords.bear
        (GeneratedSchedule.dense31 hp decode) (JointProgram.edges tree run ht owner w) x ∧
        GeneratedRates.bad F p .dense x) ≤ 3/(2:ℚ)^164 :=
  bound p hp (GeneratedSchedule.field_size decode) .dense tree run ht owner (JointSelect.addr l t k) KeyWords.bear
    (GeneratedSchedule.dense31 hp decode)

end

section
variable (tree : TreeProgram.Plan (Private (World F .swift)) H S B digest t)
    (run : Other (Private (World F .swift)) digest t → Query U)
    [∀ j, Fintype (Cells tree run ht owner j)]
    [∀ j, Nonempty (Cells tree run ht owner j)]

include hp in
theorem swift (k : Key) (decode : Fin (p^2-1) ≃ Fˣ) :
    prob (fun w : executions (Cells tree run ht owner) =>
      ∃ x, SamplerRead.Parsed (JointSelect.addr l t k) KeyWords.gold
        (GeneratedSchedule.swift62 hp decode) (JointProgram.edges tree run ht owner w) x ∧
        GeneratedRates.bad F p .swift x) ≤ 3/(2:ℚ)^165 :=
  bound p hp (GeneratedSchedule.unit_size hp decode) .swift tree run ht owner (JointSelect.addr l t k) KeyWords.gold
    (GeneratedSchedule.swift62 hp decode)

end

end CST2.FramedRates
#print axioms CST2.FramedRates.bound
#print axioms CST2.FramedRates.dense
#print axioms CST2.FramedRates.swift
