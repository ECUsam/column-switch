import FlowEmitEnd
import FlowEmitTurn

/-! Typed path builders. Erasure constructs a ProtocolPath on precisely
the source and destination states of each link. The constructor carries
only the five local reads, not a read proof for the resulting path. -/
open scoped Classical
noncomputable section
namespace CST2.FlowEmitPath
open FlowNeedBase ReverseFold ReverseThree ReverseBatch ReverseChain DrawLaw BatchLaw
open ProtocolPath HonestRun
set_option maxHeartbeats 3900000
set_option maxRecDepth 9200

variable {J : Type} {S : Supply J} {E : Type} [Field E] [Fintype E]

inductive Built (S : Supply J) (E : Type) [Field E] [Fintype E] :
    {Y : Type} → {N : ℕ} → State E Y N → ℕ → ℕ → Type 1 where
  | last {n k T : ℕ} {a : State E (Vec E k) n}
      (v : FlowEmitEnd.Final S a T) : Built S E a T 0
  | step {Y V W A U B I : Type} [Fintype I]
      [AddCommGroup V] [Module E V] [Fintype V]
      [AddCommGroup W] [Module E W] [Fintype W]
      [AddCommGroup A] [Module E A] [Fintype A]
      [AddCommGroup U] [Module E U] [AddCommGroup B] [Module E B]
      {n N s T T₀ d R m count : ℕ}
      (f : Step E (Fin n) V U) (g : Step E (Fin n) W B) (j : Step E (Fin n) A E)
      (before : State E Y N) (π : (Fin 27 ⊕ Unit ⊕ I) ≃ Fin s)
      (shift : (Fin R → E) → Fin 27 → E) (flat : (V × V) ≃ Y)
      (e : (Fin m → E) ≃ₗ[E] ReplyModel.Pair E V) (κ : (Fin R → E) → E)
      (w : Tape (Fin R → E) (Batch E I N s) E)
      (key : ∀ x, cubic f x = CubicLock.key e w.1 x)
      (batch : ∀ x, error before π shift (flat x) w.1 w.2.1 =
        old f x - (f.q.eval 0 + f.q.eval 1))
      (l : Link f g) (k : Link g j)
      (hd : RankFilter.Dist f.D d) (hg : RankFilter.Dist g.D d)
      (hj : RankFilter.Dist j.D d) (hdt : d < T)
      (group : FlowEmitTurn.Group S f g j e w (data before π shift
        (flat ∘ pick (Restore.parents f.D f.f f.g f.mask T) (CubicLock.key e) κ)) T₀ T)
      (rest : Built S E (SwitchPort.port j) T count) : Built S E before T₀ (count+1)

def erase {Y : Type} {N T d : ℕ} {a : State E Y N} : Built S E a T d → Path E a T d
  | .last v => FlowEmitEnd.last v
  | @Built.step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      f g j u π shift flat e κ w key batch l k hd hg hj hdt _ rest =>
      .step f g j u π shift flat e κ w key batch l k hd hg hj hdt (erase rest)

theorem need {Y : Type} {N T d : ℕ} {a : State E Y N}
    (p : Built S E a T d) : FlowNeed.PathNeed S (erase p) := by
  induction p with
  | last v =>
    rw [erase]
    exact FlowEmitEnd.need v
  | step f g j u π shift flat e κ w key batch l k hd hg hj hdt group rest ih =>
    rw [erase,FlowNeed.PathNeed]
    exact ⟨FlowEmitTurn.need group,ih⟩
end CST2.FlowEmitPath
#print axioms CST2.FlowEmitPath.need
