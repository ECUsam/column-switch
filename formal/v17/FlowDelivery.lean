import FlowUse

/-! A cached answer for a typed draw pinpoints a real paid transition.
The continuation consumed exactly the optional value recovered from
the stored receipt. The execution cannot have stopped for lack of fuel. -/
open scoped Classical
noncomputable section
namespace CST2.FlowDelivery
open FramedKey JointCodec FlowOwner FlowCore WorkNumbers PhaseKeys
open FlowSupplyLog FlowDraw FlowUse FlowEmitBase GateOrder
set_option maxHeartbeats 4600000
set_option maxRecDepth 19000

variable {P R V U : Type} {l : Label} {t : ℕ} {r : Profile}
    {labels : GateTape.Labels P (Ordinary R t)} {stage : P → StageId r}
    (g : Source l labels stage V U) [Nonempty (K P R)] [DecidableEq (K P R)]
    (X B : Type) (fit : ∀ p, (PadKey.padded l (labels.gate p)).length ≤ t)
    (a : ℕ) (s₀ : State V) (w : ∀ k, Cell l labels X B k) (n : ℕ)
    (d : Draw l labels stage V) (s : State V) (y : Cell l labels X B (idx d.k))

local notation "ctrl" => FlowCore.machine (driver g) a X B
local notation "history" => FlowSupplyLog.book ctrl s₀ w n

theorem first (auth : FlowSupply.Auth (FlowCodec.codec l labels X B fit stage) history (idx d.k))
    (entry : history (idx d.k) = some (s,y)) (asked : g.step s.2 = .draw d) :
    ∃ i < n, GatePath.fresh ctrl s₀ w i (idx d.k) ∧
      state ctrl w i s₀ = s ∧ y = w (idx d.k) ∧
      allowed a s.1 (FlowDraw.erase (.draw d)) ∧
      state ctrl w (i+1) s₀ = (s.1 - ((PadKey.padded l (wire labels d.k)).length + d.n),
        d.next ((slip g X B fit history d s y auth entry asked).map Slip.value)) := by
  obtain ⟨i,lt,hf,eq,ey⟩ := visit ctrl s₀ w entry
  subst y
  have pick := hf.1
  rw [← eq] at pick
  have can : allowed a s.1 (FlowDraw.erase (.draw d)) := by
    simp only [machine,instruction,driver,asked] at pick
    split at pick
    · assumption
    · contradiction
  refine ⟨i,lt,hf,eq.symm,rfl,can,?_⟩
  rw [advance,← eq,pick]
  exact FlowUse.step g X B fit history d s _ auth entry asked a can

end CST2.FlowDelivery
#print axioms CST2.FlowDelivery.first
