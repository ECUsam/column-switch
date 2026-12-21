import V16Concrete
import V16ParseZeros
import V16RankListed

/-! The two numerical rank conditions and the setup exceptions now
supply the list requirements of the canonical switch construction.
There is no separate list input for any center or mask. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.V16Concrete
open V16Theorem V16Hybrid V16RankComplete V16TailDigits
open DualRegister DualDocket V16Binding V16Parse V16Index
open HybridExperiment HybridOnline HybridTargetsFrame
open ProductAverage OnlineLoss
set_option maxRecDepth 26000
set_option maxHeartbeats 7500000
set_option genSizeOf false
set_option genInjectivity false

variable {J P S : Type} [DecidableEq J] [Fintype J]
    {Y : J → Type} [∀ j, Fintype (Y j)] [∀ j, Nonempty (Y j)]
    {p t : ℕ} (M : FreshOrder.Machine Y S) (s : S) {D : GatePath.Codec P Y}
    (d : Index D p)
    {Spec F K : Type} [Field F] [Field K] [Fintype F] [Fintype K]
    [Algebra F K] [CharP F p]

section Lists

variable {Ω : Type} [Fintype Ω] (l : Logs Spec Ω)
    (c : Config Spec F K p) (b : Blocks Ω) (a : Messages F K Ω t)

theorem from_words : listed l c b a := by
  intro w hx hc z hz
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
  have ha := V16RankRead.done c.prime (show 15 ≤ 32 by decide) (digits c) 19 (b.first w)
    (fun h => hx (.inl (.inl h)))
  have hv := V16RankRead.done c.prime (show 13 ≤ 32 by decide) (digits c) 15 (b.second w)
    (fun h => hx (.inl (.inr h)))
  have nz : a.entries w ≠ [] := List.ne_nil_of_mem hu
  have h := V16ParseZeros.zeros c (digits c) b a.streams a.entries (fun _ _ => [])
    w (journal l w) ha hv nz hc
  have ok := V16ListWords.recover c.prime (digits c) b K (Bool × Bool × Bool) c.size
    ha hv h.1 h.2 (fun fail => hx (.inr fail))
  exact V16RankListed.both c (digits c) b a.streams a.entries (fun _ _ => []) w
    (journal l w) u ha hv ok.1 ok.2

end Lists

variable {Z : Type} [Fintype Z]
    (E : Space Z t ≃ (∀ j, Y j)) (l : Logs Spec (Space Z t))
    (c : Config Spec F K p) (b : Blocks (Space Z t)) (a : Messages F K (Space Z t) t)

theorem connected (counts : Counts l (gates M s d E l (decode c b a)))
    (f : HybridTargetsTape.Online l.m l.logs)
    (r : connections M s d E l c b a) :
    wires M s d E l (decode c b a) (excluded c b) :=
  assemble M s d E l c b a (view (asRun l counts f))
    (fun _ => rfl) (fun _ => id) r (from_words l c b a)

end CST2.V16Concrete
