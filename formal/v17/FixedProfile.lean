import SetupUnion
import ConcreteTrace

/-! Conditional composition for Theorem 5.1. On a bad setup the
reported bit may be arbitrary. No fake accepted transcript or tail
distance witness is required to cover a bad setup. On a good setup,
the bit is exactly the failure of an authenticated accepted opening.
The hypotheses below do not certify that every raw protocol execution
has such a realization, or establish the code-specific exceptions. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.FixedProfile
open ConcreteTrace WorkNumbers OnlineLoss OnlineExtraction StreamExtraction PathOpening
set_option maxHeartbeats 3000000
set_option maxRecDepth 7800

variable {J P H S B X : Type} [DecidableEq J] [Fintype J] [DecidableEq S]
  {Y : J → Type} [∀ j, Fintype (Y j)] [∀ j, Nonempty (Y j)] {t : ℕ} {r : Profile}

variable {M : FreshOrder.Machine Y H} {s : H} {D : GatePath.Codec P Y}
variable {I V F K C : Type} [Fintype X] [Field F] [Field K] [Algebra F K]
  [Fintype F] [Fintype K] [Fintype C] {a b : ℕ}
  (tr : executions Y → I → PathOpening.Transcript F K C a b)
  (occurs : executions Y → I → Prop) (routing : Routing tr occurs t)
  (W : Realization M s D (invoice tr occurs routing) r S B X)
  (decode : S → List Bool → B → Option V)
  (asks : executions Y → I → S → digest → List Bool → B → V → Prop)



def bad (w : executions Y) :=
  ∃ i, occurs w i ∧ auth (log W) (registration W) decode asks w i ∧
    (opening (tr w i)).accept ∧ ¬ success (tr w i)

theorem bound (ht : 1 ≤ t) (htK : t ≤ 2^128)
    (E : SetupUnion.Events (executions Y) r)
    (output : ∀ w, ¬SetupUnion.bad E w →
      (W.flag w = true ↔ bad tr occurs routing W decode asks w))
    (good : ∀ w i, ¬SetupUnion.bad E w → occurs w i →
      agree (log W) (registration W) decode asks w i → setupOK (tr w i)) :
    realProb W.oracle (fun y => y = true) <
      (875000001/1000000000)*t/WorkBudget.K := by
  have h := PermCells.certify W.nodes
  have c := OnlineLoss.transfer W.oracle W.flag (fun w => (W.graph w).card)
    (fun b => b = true) (OnlineCells.realize h)
  apply c.trans_lt
  apply CoupledBudget.causal (log W) (registration W) decode _ (SetupUnion.bad E)
    W.hr ht htK (SetupUnion.once E W.hr)
  intro w he hfrozen hkeys hbad
  obtain ⟨i,ho,ha,hacc,fail⟩ := (output w he).mp hbad
  have ok : agree (log W) (registration W) decode asks w i := by
    intro u d p b v hx
    obtain ⟨hp,hv⟩ := ha u d p b v hx
    exact hfrozen u d p b v hp hv
  have hi : ready tr occurs w i := ⟨ho,good w i he ho ok,hacc⟩
  obtain ⟨j,hj⟩ := ProtocolCharge.locate _ (routing w i hi) hi.2.1 hacc fail
  exact hkeys j ⟨i,hi,hj⟩

theorem paper (ht : 1 ≤ t) (htK : t ≤ 2^128)
    (E : SetupUnion.Events (executions Y) r)
    (output : ∀ w, ¬SetupUnion.bad E w →
      (W.flag w = true ↔ bad tr occurs routing W decode asks w))
    (good : ∀ w i, ¬SetupUnion.bad E w → occurs w i →
      agree (log W) (registration W) decode asks w i → setupOK (tr w i)) :
    realProb W.oracle (fun y => y = true) < (875020/1000000)*t/WorkBudget.K :=
  OnlineExtraction.paper (bound tr occurs routing W decode asks ht htK E output good)

end CST2.FixedProfile
#print axioms CST2.FixedProfile.bound
#print axioms CST2.FixedProfile.paper
