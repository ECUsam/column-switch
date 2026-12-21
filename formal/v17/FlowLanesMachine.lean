import FlowLanesRead

/-! A concrete machine instruction that decodes exactly the requested
word prefix. An exhausted run passes none to its continuation. All
successful values agree with the typed decoder, even on revisits. -/
open scoped Classical
noncomputable section
namespace CST2.FlowLanesMachine
open FramedKey JointCodec FlowOwner FlowCore
set_option maxHeartbeats 2400000
set_option maxRecDepth 12400

variable {P R U W V T : Type} {t n m j : ℕ}
    (l : Label) (labels : GateTape.Labels P (Ordinary R t))
    (k : K P R) (h : n+1 ≤ KeyWords.size l t (wire labels k))
    [Fintype W] [Fintype U]
    (e : PadKey.Block ≃ (Fin m → W)) (p : LimbProduct.Schedule W U)
    (hj : j ≤ (n+1)*m) (next : Option U → V)

def parse (v : Fin (n+1) → PadKey.Block) : Option U :=
  LimbSampling.run j (LimbProduct.program p) (LimbCutoff.take hj (LimbRate.flatten (n+1) e v))

def frame : Op l labels V :=
  .frame k n h (fun v => next (parse e p hj v))

theorem pick : position (frame l labels k h e p hj next) = some (idx k) := rfl

variable (g : Driver l labels V T) (a : ℕ) (s : State V)
    [Nonempty (K P R)] (X B : Type) (u : Cell l labels X B (idx k))

theorem step (op : instruction g a s = frame l labels k h e p hj next) :
    (machine g a X B).step s (idx k) u =
      (s.1 - ((PadKey.padded l (wire labels k)).length+n),
        next (parse e p hj (FlowOwner.read l labels k h u))) := by
  change update X B s (idx k) u (instruction g a s) = _
  rw [op,frame,update,dite_eq_left rfl]

variable [Nonempty W]
theorem value (base : U) (op : instruction g a s = frame l labels k h e p hj next)
    {x : U} (ok : parse e p hj (FlowOwner.read l labels k h u) = some x) :
    (machine g a X B).step s (idx k) u =
      (s.1 - ((PadKey.padded l (wire labels k)).length+n),next (some x)) ∧
    PhaseDeskTyped.accepted (FlowLanesRead.decoder l labels X B k e p base) u x := by
  rw [step l labels k h e p hj next g a s X B u op,ok]
  exact ⟨rfl,FlowLanesRead.accepted_cut l labels X B k e h u p base hj ok⟩

end CST2.FlowLanesMachine
#print axioms CST2.FlowLanesMachine.pick
#print axioms CST2.FlowLanesMachine.step
#print axioms CST2.FlowLanesMachine.value
