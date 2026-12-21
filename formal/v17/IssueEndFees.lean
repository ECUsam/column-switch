import IssueEndList
import PhaseRule

/-! Exact prices of the terminal claims in their original order. The
ordinary degree bound is read from the accepted packet checks rather
than assumed separately for each polynomial. -/
open scoped Classical
noncomputable section
namespace CST2.IssueEndFees
open FlowNeedBase ReverseEnd ReverseBatch HonestEnd HonestRun Tensor ProtocolPath IssueClaim
open PhaseRule WorkNumbers IssueEndList
set_option maxHeartbeats 1900000
set_option maxRecDepth 9000

variable {E : Type} [Field E] [Fintype E] {r : Profile} {k n s T : ℕ}

def Priced (r : Profile) : Test → ℚ → Prop
  | @Test.mk Z _ f _, c => Primitive Z r f c

omit [Fintype E] in
theorem draw (a : State E (Vec E k) n) (x : Vec E k)
    (hn : n = r.last.n) (hs : s = r.last.s) (ht : T = r.last.T) :
    Primitive (Fin s → Fin n) r (miss a T x) (WorkNumbers.sampling r.last) :=
  .last a x (Equiv.refl _) hn hs ht

theorem batch (a : State E (Vec E k) n) (x : Vec E k) (d : Fin s → Fin n)
    (hq : Fintype.card E = q r ^ 3) :
    Primitive (Fin s → E) r (cancel a x d) (beta r) :=
  .batch a x d (Equiv.refl _) hq

theorem quadratic (x w : Vec E (k+1)) (g : Polynomial E)
    (hq : Fintype.card E = q r ^ 3) (hg : g.natDegree ≤ 2) :
    Primitive E r (accident x w g) (beta r) :=
  .quadratic x w g (Equiv.refl _) hq hg

theorem suffix_prices (x y : Vec E k) {t : Word E k} {fs : List (Packet E)}
    {ν goal : E} (hq : Fintype.card E = q r ^ 3)
    (shape : ordinary k t fs) (ok : checks fs ν goal) :
    List.Forall₂ (Priced r) (suffix k x y fs) (List.replicate k (beta r)) := by
  induction k generalizing fs ν with
  | zero =>
    cases fs with
    | nil => exact .nil
    | cons => exact False.elim shape
  | succ k ih =>
    cases fs with
    | nil => exact False.elim shape
    | cons p ps =>
      rw [ordinary] at shape
      rw [checks] at ok
      have deg := ok.1
      rw [shape.1] at deg
      rw [suffix,List.replicate_succ]
      exact .cons (quadratic x y p.g hq deg)
        (ih (fold p.challenge x) (fold p.challenge y) shape.2.2.2 ok.2.2.2.2)

theorem prices {a : State E (Vec E k) n} {d : Fin s → Fin n} {x y : Vec E k}
    {η : Fin s → E} {ν : E} {t : Word E k} {fs : List (Packet E)}
    {wire : total a x d η = HonestBatch.dot y x - ν}
    (hq : Fintype.card E = q r ^ 3) (hn : n = r.last.n) (hs : s = r.last.s)
    (ht : T = r.last.T)
    (ok : (program (.last (T:=T) a d x y η ν t fs wire)).accept) :
    List.Forall₂ (Priced r) (tests (.last (T:=T) a d x y η ν t fs wire))
      (WorkNumbers.sampling r.last :: List.replicate (k+1) (beta r)) := by
  rw [program] at ok
  rw [tests,List.replicate_succ]
  exact .cons (draw a x hn hs ht)
    (.cons (batch a x d hq) (suffix_prices x y hq ok.2.1 ok.2.2))

end CST2.IssueEndFees
#print axioms CST2.IssueEndFees.draw
#print axioms CST2.IssueEndFees.batch
#print axioms CST2.IssueEndFees.quadratic
#print axioms CST2.IssueEndFees.suffix_prices
#print axioms CST2.IssueEndFees.prices
