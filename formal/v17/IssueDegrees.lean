import IssueEndFees

/-! The degree test does not need terminal acceptance. Malformed
answers with the right ordinary shape and degree still have prices. -/
open scoped Classical
noncomputable section
namespace CST2.IssueDegrees
open IssueEndFees
open FlowNeedBase ReverseEnd ReverseBatch HonestEnd HonestRun Tensor ProtocolPath IssueClaim
open PhaseRule WorkNumbers IssueEndList
set_option maxHeartbeats 1900000
set_option maxRecDepth 9000

variable {E : Type} [Field E] [Fintype E] {r : Profile} {k n s T : ℕ}


def Bounded (fs : List (Packet E)) : Prop := ∀ p ∈ fs, p.g.natDegree ≤ 2

theorem suffix_prices (x y : Vec E k) {t : Word E k} {fs : List (Packet E)}
    (hq : Fintype.card E = q r ^ 3)
    (shape : ordinary k t fs) (ok : Bounded fs) :
    List.Forall₂ (Priced r) (suffix k x y fs) (List.replicate k (beta r)) := by
  induction k generalizing fs with
  | zero =>
    cases fs with
    | nil => exact .nil
    | cons => exact False.elim shape
  | succ k ih =>
    cases fs with
    | nil => exact False.elim shape
    | cons p ps =>
      rw [ordinary] at shape
      have deg := ok p (List.mem_cons_self)
      have rest : Bounded ps := fun j hj => ok j (List.mem_cons_of_mem _ hj)
      rw [suffix,List.replicate_succ]
      exact .cons (quadratic x y p.g hq deg)
        (ih (fold p.challenge x) (fold p.challenge y) shape.2.2.2 rest)

theorem prices {a : State E (Vec E k) n} {d : Fin s → Fin n} {x y : Vec E k}
    {η : Fin s → E} {ν : E} {t : Word E k} {fs : List (Packet E)}
    {wire : total a x d η = HonestBatch.dot y x - ν}
    (hq : Fintype.card E = q r ^ 3) (hn : n = r.last.n) (hs : s = r.last.s)
    (ht : T = r.last.T)
    (shape : ordinary k t fs) (ok : Bounded fs) :
    List.Forall₂ (Priced r) (tests (.last (T:=T) a d x y η ν t fs wire))
      (WorkNumbers.sampling r.last :: List.replicate (k+1) (beta r)) := by
  rw [tests,List.replicate_succ]
  exact .cons (draw a x hn hs ht)
    (.cons (batch a x d hq) (suffix_prices x y hq shape ok))


end CST2.IssueDegrees
#print axioms CST2.IssueDegrees.suffix_prices
#print axioms CST2.IssueDegrees.prices
