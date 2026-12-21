import ReverseEnd
import SwitchPort

/-! A closed grammar of reverse programs. One constructor finishes
with a disclosed vector. The other prepends exactly three solves, one
coefficient lock and an old batch. There is no constructor taking an
arbitrary soundness predicate or recovery oracle. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.ProtocolPath
open ReverseFold ReverseThree ReverseBatch ReverseChain DrawLaw BatchLaw HonestRun Tensor
set_option maxHeartbeats 3800000
set_option maxRecDepth 7000

variable {E : Type} [Field E] [Fintype E]

inductive Path (E : Type) [Field E] [Fintype E] :
    {Y : Type} → {N : ℕ} → State E Y N → ℕ → ℕ → Type 1 where
  | last {n s k T : ℕ} (a : State E (Vec E k) n)
      (d : Fin s → Fin n) (x w : Vec E k) (η : Fin s → E) (ν : E)
      (t : Word E k) (fs : List (Packet E))
      (wire : ReverseEnd.total a x d η = HonestBatch.dot w x - ν) :
      Path E a T 0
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
      (rest : Path E (SwitchPort.port j) T count) : Path E before T₀ (count+1)

variable {Y : Type} {N T d : ℕ} {a : State E Y N}

def program {Y : Type} {N T d : ℕ} {a : State E Y N} : Path E a T d → Leg (valid a T) (fun _ : Unit => True)
  | .last u draw x w η ν t fs wire =>
      { run := fun _ => some x
        accept := ReverseEnd.accepted draw u x w ν t fs
        bad := ReverseEnd.fault T draw u x w η fs
        back := fun ha ok _ _ => ⟨x,rfl,ReverseEnd.terminal T draw u x w η ν t fs wire ha ok⟩ }
  | @Path.step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f g j u π shift flat e κ w key batch l k hd hg hj hdt rest =>
      ReverseChain.bind (SwitchPort.adjust j (turn f g j u π shift flat e κ w T key batch l k hd hg hj hdt))
        (program rest)

theorem reverse (p : Path E a T d) (ha : (program p).accept) (ok : ¬(program p).bad) :
    ∃ x, (program p).run () = some x ∧ T ≤ (support a x).card ∧ a.delta x = 0 :=
  (program p).back ha ok () trivial

end CST2.ProtocolPath
#print axioms CST2.ProtocolPath.reverse
