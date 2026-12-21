import FlowEmitBase
import FlowNeed

/-! Typed terminal assembly. The challenge word and the message packets
come from the same list of quadratic receipts. The disclosed vector and
the two terminal draws determine the initial scalar by the wire equation. -/
open scoped Classical
noncomputable section
namespace CST2.FlowEmitEnd
open FlowEmitBase FlowNeedBase ReverseEnd ReverseBatch HonestEnd HonestRun Tensor
open ProtocolPath Polynomial
set_option maxHeartbeats 600000
set_option maxRecDepth 7600

variable {J : Type} {S : Supply J} {E : Type} [Field E] [Fintype E]
    {n s T k : ℕ} {x y : Vec E k}

inductive Folds (S : Supply J) (E : Type) [Field E] [Fintype E] :
    {k : ℕ} → Vec E k → Vec E k → Word E k → List (Packet E) → Type where
  | nil (x y : Vec E 0) : Folds S E x y () []
  | cons {k : ℕ} (x y : Vec E (k+1)) (g : E[X]) (early : E)
      (r : Slip S (accident x y g)) {t : Word E k} {fs : List (Packet E)}
      (rest : Folds S E (fold r.value x) (fold r.value y) t fs) :
      Folds S E x y (r.value,t) (⟨false,0,early,g,r.value⟩ :: fs)

theorem sequence {t : Word E k} {fs : List (Packet E)} (a : Folds S E x y t fs) :
    ordinary k t fs ∧ FlowNeedEnd.Reads S k x y fs := by
  induction a with
  | nil => exact ⟨trivial,trivial⟩
  | cons _ _ g early r rest ih =>
    exact ⟨⟨rfl,rfl,rfl,ih.1⟩,read r,fun _ => ih.2⟩

variable {a : State E (Vec E k) n}

structure Final (S : Supply J) (a : State E (Vec E k) n) (T : ℕ) where
  samples : ℕ
  x : Vec E k
  y : Vec E k
  draw : Slip S (miss (s:=samples) a T x)
  batch : Slip S (cancel a x draw.value)
  challenges : Word E k
  packets : List (Packet E)
  rounds : Folds S E x y challenges packets

def last (p : Final S a T) : Path E a T 0 :=
  .last a p.draw.value p.x p.y p.batch.value
    (HonestBatch.dot p.y p.x - total a p.x p.draw.value p.batch.value)
    p.challenges p.packets (sub_sub_cancel _ _).symm

theorem need (p : Final S a T) : FlowNeed.PathNeed S (last p) := by
  rw [last,FlowNeed.PathNeed]
  exact ⟨read p.draw,fun _ => ⟨read p.batch,fun _ => (sequence p.rounds).2⟩⟩
end CST2.FlowEmitEnd
#print axioms CST2.FlowEmitEnd.sequence
#print axioms CST2.FlowEmitEnd.need
