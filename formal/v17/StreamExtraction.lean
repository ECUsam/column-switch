import PathOpening
import StreamCausal

/-! A finite-stream extraction theorem. Declared openings have typed
reverse paths. Registration, state and local fee hypotheses are exposed
separately. The proof does not assume a global bad-event inclusion. -/
open scoped Classical
noncomputable section
namespace CST2.StreamExtraction
open PathOpening ProductAverage TreeFreeze TreeCount
set_option maxHeartbeats 3100000
set_option maxRecDepth 7200

variable {Ω I S B D X V F K C : Type} [Fintype Ω] [DecidableEq S] [DecidableEq D]
  [Fintype D] [Field F] [Field K] [Algebra F K] [Fintype K] [Fintype C]
  {t a b : ℕ} {r : WorkNumbers.Profile}
  (L : StreamUnion.Log Ω t r) (A : StreamCausal.Data S B D X L)
  (decode : S → List Bool → B → Option V)
  (asks : Ω → I → S → D → List Bool → B → V → Prop)
  (tr : Ω → I → Transcript F K C a b) (occurs : Ω → I → Prop)

def auth (w : Ω) (i : I) := ∀ s d p u v, asks w i s d p u v →
  Path (A.lines w) A.slot (A.m w) (s,[]) d p u ∧ decode s p u = some v

def agree (w : Ω) (i : I) := ∀ s d p u v, asks w i s d p u v →
  frozen (A.lines w) A.slot (first (A.m w) (A.R w)) (decode s p) s d p = some v

/-- One bad opening anywhere in the execution. The conclusion also
requires agreement on every requested and decoded position. -/
def failure (w : Ω) :=
  ∃ i, occurs w i ∧ auth L A decode asks w i ∧ (opening (tr w i)).accept ∧
    ¬(agree L A decode asks w i ∧ success (tr w i))

variable [Fintype F]
  (slot : ∀ w i, Fin (entries (tr w i)).length → Fin t)

/-- Several openings and several occurrences may share the same slot. -/
def assigned (j : Fin t) (w : Ω) : Prop :=
  ∃ i, occurs w i ∧ ∃ k, slot w i k = j ∧ (entries (tr w i)).get k

variable [Nonempty Ω] [Nonempty D] [Fintype X]

theorem independent (setup : Ω → Prop)
    (hr : r ∈ WorkNumbers.profiles) (ht : 1 ≤ t) (htK : t ≤ 2^128)
    (hs : prob setup ≤ r.setup)
    (hl : ∀ w i, ¬setup w → occurs w i → agree L A decode asks w i → setupOK (tr w i))
    (recorded : ∀ j w, assigned tr occurs slot j w → L.fail j w) :
    prob (failure L A decode asks tr occurs) <
      (875000001/1000000000)*t/WorkBudget.K := by
  apply StreamCausal.clean L A decode _ setup hr ht htK hs
  intro w hsetup hfrozen hkeys
  rintro ⟨i,ho,ha,hacc,hbad⟩
  have hsame : agree L A decode asks w i := by
    intro s d p u v he
    obtain ⟨hp,hv⟩ := ha s d p u v he
    exact hfrozen s d p u v hp hv
  have hf : ¬ success (tr w i) := fun h => hbad ⟨hsame,h⟩
  obtain ⟨k,hk⟩ := failure_index _ (hl w i hsetup ho hsame) hacc hf
  exact hkeys (slot w i k) (recorded _ w ⟨i,ho,k,rfl,hk⟩)

end CST2.StreamExtraction
#print axioms CST2.StreamExtraction.independent
