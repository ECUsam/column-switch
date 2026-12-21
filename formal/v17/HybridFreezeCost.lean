import HybridFreezeCount
import HybridFreezePath

/-! Appendix D.3. One stopped-log budget for all authenticated positions.
The level hit can include a termination during address preprocessing.
An entry in the supplied clock counts distinct raw inputs apart from
recognized work finals. A parser is required only along paths where all
computed targets are avoided. The fresh-coordinate presentation and
causality of the experiment are explicit hypotheses. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.HybridFreezeCost
open HybridFreeze HybridFreezePath HybridFreezeCount ProductAverage
set_option maxHeartbeats 800000

variable {S B D V : Type} {m : ℕ}

/-- Registration is unsuccessful if any authenticated payload at any
position is absent or disagrees with the deterministic prefix replay. -/
def Discrepancy (L : Log S B D m) (blocks : S → ℕ)
    (decode : S → List Bool → List B → Option V) : Prop :=
  ∃ s root route bs v, Auth L blocks s root route bs ∧ decode s route bs = some v ∧
    (frozen L blocks s root route).bind (decode s route) ≠ some v

/-- A single event simultaneously covers level collisions, the
local hazards and failure of any authenticated canonical opening. -/
def Failure (L : Log S B D m) (levels : Fin m → Finset D) (blocks : S → ℕ)
    (decode : S → List Bool → List B → Option V) : Prop :=
  (∃ i, L.frame i = .level ∧ output L i ∈ levels i) ∨ ¬ Clean L ∨
    Discrepancy L blocks decode

theorem no_discrepancy {L : Log S B D m} {blocks : S → ℕ}
    {decode : S → List Bool → List B → Option V}
    (parse : Parsed L) (ok : Clean L) : ¬ Discrepancy L blocks decode := by
  rintro ⟨s,root,route,bs,v,auth,canon,h⟩
  apply h
  rw [freeze parse ok auth]
  exact canon

variable [DecidableEq D] [Fintype D]

theorem cover {L : Log S B D m} {levels : Fin m → Finset D}
    {blocks : S → ℕ} {decode : S → List Bool → List B → Option V}
    (parse : (∀ i, output L i ∉ targets L levels i) → Parsed L)
    (bad : Failure L levels blocks decode) :
    ∃ i, output L i ∈ targets L levels i := by
  by_contra! ok
  rcases bad with ⟨i,hf,hit⟩|dirty|disagree
  · exact ok i (level_hit hf hit)
  · exact dirty (clean ok)
  · exact no_discrepancy (parse ok) (clean ok) disagree

variable {Ω X : Type} [Fintype Ω] [Fintype X] [Nonempty D]

/-- Adaptive budgets are averaged per execution. A grammar-specific
preprocessor supplies the level sets. A first-registration schedule may
be supplied directly or through TreeCount.registration_cap. -/
theorem expected (K : ℕ) (M N U : Ω → ℕ)
    (logs : ∀ w, Log S B D (M w)) (levels : ∀ w, Fin (M w) → Finset D)
    (blocks : S → ℕ) (decode : S → List Bool → List B → Option V)
    (e : ℕ → Ω ≃ X × D) (hm : ∀ w, M w ≤ K)
    (parse : ∀ w, (∀ i, output (logs w) i ∉ targets (logs w) (levels w) i) → Parsed (logs w))
    (starts : ∀ w, (logs w).starts.card ≤ 212990)
    (hl : ∀ w i, (logs w).frame i = .level → (levels w i).card ≤ 212990)
    (regs : ∀ w s, (TreeCount.known (logs w).birth s (M w)).card ≤ N w + U w)
    (out : ∀ w (i : Fin (M w)), output (logs w) i = (e i.val w).2)
    (causal : ∀ k, k < K → ∀ x u v,
      let F := fun w => HybridTargetsCost.padded (targets (logs w) (levels w)) k
      F ((e k).symm (x,u)) = F ((e k).symm (x,v))) :
    prob (fun w => Failure (logs w) (levels w) blocks decode) ≤
      (∑ w, (((M w).choose 2 + M w * (N w + U w) + M w * 212990 : ℕ) : ℚ)
        / Fintype.card D) / Fintype.card Ω := by
  refine HybridTargetsCost.expected K M N U
    (fun w => targets (logs w) (levels w)) e _ hm ?_ ?_ causal
  · exact fun w => cap (starts w) (hl w) (regs w)
  · intro w bad
    obtain ⟨i,hit⟩ := cover (parse w) bad
    rw [out] at hit
    exact ⟨i,hit⟩

end CST2.HybridFreezeCost
