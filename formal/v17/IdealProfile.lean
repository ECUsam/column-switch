import PermBridge
import FixedProfile

/-! A bound whose left side is an average over complete permutations.
The compiler is chosen here and does not have to be supplied as an
equivalence of terminal probabilities. Connecting the other oracles
to the same compiled strategy is an explicit refinement obligation. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.IdealProfile
open ConcreteTrace WorkNumbers OnlineLoss OnlineExtraction StreamExtraction PathOpening
open PermPath PermProgram PadKey PermStrategy
set_option maxHeartbeats 3300000
set_option maxRecDepth 8000

abbrev Experiment := Program (Block × PermPath.Capacity) Bool

variable {t : ℕ} (c : Experiment) (htK : t ≤ 2^128)

def strategy : Exec Bool t 0 :=
  PermBridge.strategy xorRate rate_size capacity_size htK c

theorem tape :
    ∃ n : ℕ, 0 < n ∧ ∃ flag : Fin n → Bool, ∃ graph : Fin n → Graph,
      PermCells.Nodes xorRate flag (fun u => (graph u).card) graph ∅ (strategy c htK) univ ∧
      Matches (strategy c htK) flag (fun u => (graph u).card) ∧
      (∀ u, PermSteps.Later xorRate ∅ (graph u)) ∧
      ∀ bad : Bool → Prop, PermBridge.mass t c bad ≤ ProductAverage.prob (fun u => bad (flag u)) +
        (∑ u, WorkBudget.sponge t (graph u).card) / (n:ℚ) :=
  PermBridge.tape xorRate rate_size capacity_size htK c

variable {J P H S B X : Type} [DecidableEq J] [Fintype J] [DecidableEq S]
  {Y : J → Type} [∀ j, Fintype (Y j)] [∀ j, Nonempty (Y j)] {r : Profile}

variable {M : FreshOrder.Machine Y H} {s : H} {D : GatePath.Codec P Y}
variable {I V F K C : Type} [Fintype X] [Field F] [Field K] [Algebra F K]
  [Fintype F] [Fintype K] [Fintype C] {a b : ℕ}
  (tr : executions Y → I → PathOpening.Transcript F K C a b)
  (occurs : executions Y → I → Prop) (routing : Routing tr occurs t)
  (W : Realization M s D (invoice tr occurs routing) r S B X)
  (decode : S → List Bool → B → Option V)
  (asks : executions Y → I → S → digest → List Bool → B → V → Prop)
theorem paper (ht : 1 ≤ t) (linked : W.oracle = strategy c htK)
    (E : SetupUnion.Events (executions Y) r)
    (output : ∀ w, ¬SetupUnion.bad E w →
      (W.flag w = true ↔ FixedProfile.bad tr occurs routing W decode asks w))
    (good : ∀ w i, ¬SetupUnion.bad E w → occurs w i →
      agree (log W) (registration W) decode asks w i → setupOK (tr w i)) :
    PermBridge.mass t c (fun b => b = true) < (875020/1000000)*t/WorkBudget.K := by
  have id : PermBridge.mass t c (fun b => b = true) = realProb (strategy c htK) (fun b => b = true) :=
    PermBridge.exact_mass xorRate rate_size capacity_size htK c _
  rw [id,← linked]
  exact FixedProfile.paper tr occurs routing W decode asks ht htK E output good

end CST2.IdealProfile
#print axioms CST2.IdealProfile.tape
#print axioms CST2.IdealProfile.paper
