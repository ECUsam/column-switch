import ProtocolCharge
import CoupledBudget
import OnlineCells
import CausalBinding

/-! The public experiment uses real coins at every permutation node.
Its Boolean report is matched against the independent machine only on
the nonempty cells of the simulated execution. Both experiments stop
at the actual number of charged permutation entries. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.OnlineExtraction
open OnlineLoss OnlineCells PathOpening StreamExtraction ProtocolCharge
open ProductAverage WorkNumbers
set_option maxHeartbeats 2300000
set_option maxRecDepth 7500

variable {Ω I S B D X V F K C : Type} [Field F] [Field K] [Algebra F K]
  [Fintype F] [Fintype K] [Fintype C] {a b t : ℕ} {r : Profile}
  (tr : Ω → I → Transcript F K C a b) (occurs : Ω → I → Prop)

def ready (w : Ω) (i : I) := occurs w i ∧ setupOK (tr w i) ∧ (opening (tr w i)).accept

abbrev Routing (t : ℕ) :=
  ∀ w i, ready tr occurs w i → Route t (entries (tr w i))

def invoice (routing : Routing tr occurs t) (j : Fin t) (w : Ω) :=
  ∃ i, ∃ h : ready tr occurs w i, ProtocolCharge.first (routing w i h) j

variable [Fintype Ω] [Nonempty Ω] [DecidableEq S] [DecidableEq D]
  [Fintype D] [Nonempty D] [Fintype X]
  (L : StreamUnion.Log Ω t r) (A : StreamCausal.Data S B D X L)
  (decode : S → List Bool → B → Option V)
  (asks : Ω → I → S → D → List Bool → B → V → Prop)

def report (w : Ω) : Bool := decide (failure L A decode asks tr occurs w)

/-- Conditional security of the real execution tree. The accounting
uses the *same* sample path for P, its tree registrations and its work
log. The second disjunct of failure permits a stronger report covering
authenticated inconsistencies as well as extraction failures. -/
theorem real (routing : Routing tr occurs t) (hlog : L.fail = invoice tr occurs routing)
    (d : Exec Bool t 0) (cells : Cells (report tr occurs L A decode asks) A.P d univ)
    (setup : Ω → Prop) (hr : r ∈ profiles) (ht : 1 ≤ t) (htK : t ≤ 2^128)
    (hs : prob setup ≤ r.setup)
    (hl : ∀ w i, ¬setup w → occurs w i → agree L A decode asks w i → setupOK (tr w i)) :
    realProb d (fun b => b = true) <
      (875000001/1000000000)*t/WorkBudget.K := by
  have c := transfer d (report tr occurs L A decode asks) A.P (fun b => b = true)
    (OnlineCells.realize cells)
  have eq : (fun w => report tr occurs L A decode asks w = true) =
      failure L A decode asks tr occurs := by
    funext w
    simp only [report,decide_eq_true_eq]
  rw [eq] at c
  apply c.trans_lt
  apply CoupledBudget.causal L A decode _ setup hr ht htK hs
  intro w hsetup hfrozen hkeys
  rintro ⟨i,ho,ha,hacc,hbad⟩
  have he : agree L A decode asks w i := by
    intro s d p u v hx
    obtain ⟨hp,hv⟩ := ha s d p u v hx
    exact hfrozen s d p u v hp hv
  have hi : ready tr occurs w i := ⟨ho,hl w i hsetup ho he,hacc⟩
  obtain ⟨j,hj⟩ := ProtocolCharge.locate _ (routing w i hi) hi.2.1 hacc
    (fun h => hbad ⟨he,h⟩)
  apply hkeys j
  rw [hlog]
  exact ⟨i,hi,hj⟩

theorem paper {d : Exec Bool t 0}
    (h : realProb d (fun b => b = true) <
      (875000001/1000000000)*t/WorkBudget.K) :
    realProb d (fun b => b = true) < (875020/1000000)*t/WorkBudget.K :=
  h.trans_le (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by decide +kernel) (Nat.cast_nonneg _)) WorkBudget.posK.le)

end CST2.OnlineExtraction
#print axioms CST2.OnlineExtraction.real
#print axioms CST2.OnlineExtraction.paper
