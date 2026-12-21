import RootBinding
import AdaptiveExtraction

/-! On the very same clean event, any two accepted openings indexed by
the same frozen header have a common witness. The header is obtained
from the ordered tree log, not chosen separately for the two openings. -/
open scoped Classical
noncomputable section
namespace CST2.CausalBinding
open Tensor Lift Coordinates RecordGeometry CST2.Bind Head PathOpening StreamExtraction
open TreeFreeze TreeCount RootBinding ProductAverage
set_option maxHeartbeats 1700000
set_option maxRecDepth 5800

variable {Ω I S B D X V F K C : Type} [Fintype Ω] [DecidableEq S] [DecidableEq D]
  [Fintype D] [Field F] [Field K] [Algebra F K] [Fintype K] [Fintype C]
  {t a b n : ℕ} {r : WorkNumbers.Profile}
  (L : StreamUnion.Log Ω t r) (A : StreamCausal.Data S B D X L)
  (decode : S → List Bool → B → Option V)
  (asks : Ω → I → S → D → List Bool → B → V → Prop)
  (tr : Ω → I → Transcript F K C a b) (occurs : Ω → I → Prop)

def table (view : V → Option (Word Bool a → F)) (paths : Fin n → List Bool)
    (w : Ω) (s : S) (d : D) (k : Fin n) :=
  (frozen (A.lines w) A.slot (first (A.m w) (A.R w))
    (decode s (paths k)) s d (paths k)).bind view

def accepted (w : Ω) (i : I) :=
  occurs w i ∧ auth L A decode asks w i ∧ (opening (tr w i)).accept

theorem clean (w : Ω) (h : ¬failure L A decode asks tr occurs w)
    (i : I) (hi : accepted L A decode asks tr occurs w i) :
    agree L A decode asks w i ∧ success (tr w i) :=
  of_not_not fun hf => h ⟨i,hi.1,hi.2.1,hi.2.2,hf⟩

def consistent (w : Ω) : Prop :=
  ∀ i j, accepted L A decode asks tr occurs w i → accepted L A decode asks tr occurs w j →
  ∀ (n : ℕ) (G : Fin n → Word Bool b → F) (paths : Fin n → List Bool)
    (view : V → Option (Word Bool a → F)) (s : S) (d : D)
    (T : ℕ) (z : Word K a × Word K b) (v : K),
    let tab := table L A decode view paths w s d
    pinned G tab T z v (tr w i) → pinned G tab T z v (tr w j) →
    (opening (tr w i)).out = (opening (tr w j)).out ∧ ∃ X₀, parents G tab T z v X₀ ∧
      (opening (tr w i)).reader X₀ = (tr w i).answer ∧
      (opening (tr w j)).reader X₀ = (tr w j).answer

theorem simultaneous (w : Ω) (h : ¬failure L A decode asks tr occurs w) :
    consistent L A decode asks tr occurs w := by
  intro i j hi hj n G paths view s d T z v tab hp hq
  exact RootBinding.common G tab T z v _ _ hp hq
    (clean L A decode asks tr occurs w h i hi).2 (clean L A decode asks tr occurs w h j hj).2

theorem no_extra_charge :
    prob (fun w => ¬consistent L A decode asks tr occurs w) ≤
      prob (failure L A decode asks tr occurs) := by
  have mono (p q : Ω → Prop) (sub : ∀ w, p w → q w) : prob p ≤ prob q := by
    unfold prob
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,sub w (Finset.mem_filter.mp hw).2⟩
  apply mono
  intro w hw
  by_contra h
  exact hw (simultaneous L A decode asks tr occurs w h)

end CST2.CausalBinding
#print axioms CST2.CausalBinding.clean
#print axioms CST2.CausalBinding.simultaneous
#print axioms CST2.CausalBinding.no_extra_charge
