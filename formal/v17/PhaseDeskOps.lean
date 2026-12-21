import PhaseDeskKeys

/-! Concrete head and terminal instructions. Their tests and prices
are computed from the protocol arguments. The cast in 'instruction'
only aligns this price with that of the decoded key. -/
open scoped Classical
noncomputable section
namespace CST2.PhaseDeskOps
open PhaseRule PhaseKeys PhaseDeskTyped PhaseDesk WorkNumbers GatePath
open Tensor Lift Coordinates RecordGeometry CST2.Bind Head PathOpening
set_option maxHeartbeats 3800000
set_option maxRecDepth 7200

variable {r : Profile}

section HeadTests
variable {F K C : Type} [Field F] [Field K] [Algebra F K]
  [Fintype F] [Fintype K] [Fintype C] {a b : ℕ}
  (o : Transcript F K C a b) (fit : HeadFees.Fits o r) (ok : setupOK o)

include fit ok in
theorem anchor :
    Primitive (Word K a × Word K b) r (fun z => ¬ Valid K o.D o.Y o.T o.m z) (beta r) :=
  .anchor o (Equiv.refl _) fit ok

include fit ok in
theorem projection (hz : Valid K o.D o.Y o.T o.m o.z)
    (hq : o.q o.star = query F (chi b o.z.2) o.val) :
    Primitive (Draw K C a) r
      (fun y => y ∈ sampleFailures o.D o.Y o.T o.q₀ o.q) (beta r) :=
  .projection o (Equiv.refl _) fit ok hz hq
end HeadTests

section TerminalTests
variable {E V : Type} [Field E] {n s T k : ℕ}

theorem last (a : ReverseBatch.State E V n) (v : V)
    (hn : n = r.last.n) (hs : s = r.last.s) (ht : T = r.last.T) :
    Primitive (Fin s → Fin n) r (ReverseEnd.miss a T v) (sampling r.last) :=
  .last a v (Equiv.refl _) hn hs ht

variable [Fintype E]

theorem batch (a : ReverseBatch.State E V n) (v : V) (d : Fin s → Fin n)
    (hq : Fintype.card E = q r ^ 3) :
    Primitive (Fin s → E) r (ReverseEnd.cancel a v d) (beta r) :=
  .batch a v d (Equiv.refl _) hq

theorem quadratic (v w : HonestRun.Vec E (k+1)) (g : Polynomial E)
    (hq : Fintype.card E = q r ^ 3) (hg : g.natDegree ≤ 2) :
    Primitive E r (HonestEnd.accident v w g) (beta r) :=
  .quadratic v w g (Equiv.refl _) hq hg
end TerminalTests

variable {J P H U : Type} {Y : J → Type} {D : Codec P Y} {k : J}
  [Fintype U] {f : U → Prop} {fee : ℚ}
  (d : Decoder (Y k) U) (cert : Primitive U r f fee) (price : charge D r k = fee)

def instruction : Op (Y k) r (charge D r k) := .test d f (price.symm ▸ cert)

variable [DecidableEq J] [∀ j, Nonempty (Y j)]
  {M : FreshOrder.Machine Y H} {s : H} {A : Dispatch H D r} {t : ℕ}
  {w : ∀ j, Y j} {x : U}

theorem scalar (a : PhaseDeskRead.Access M s D w t k)
    (matchOp : issuedOp M s D A t w k = instruction d cert price)
    (value : accepted d (w k) x) :
    Nonempty (PhaseBuildRead.Key M s D (desk M s D A t) w t f x) := by
  have h : PhaseDeskRead.Read M s D w A t k f x :=
    ⟨a,d,price.symm ▸ cert,matchOp,value⟩
  exact ⟨PhaseDeskKeys.key h⟩

end CST2.PhaseDeskOps
#print axioms CST2.PhaseDeskOps.anchor
#print axioms CST2.PhaseDeskOps.projection
#print axioms CST2.PhaseDeskOps.last
#print axioms CST2.PhaseDeskOps.batch
#print axioms CST2.PhaseDeskOps.quadratic
#print axioms CST2.PhaseDeskOps.scalar
