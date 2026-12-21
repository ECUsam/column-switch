import StreamUnion
import TreeHistory

/-! Appendix B. From a causal ordered tree log to the independent-stream
bound. The list of registration slots has the actual length N+U on each
path. No separate cap on registered roots or padded-target condition is
required. -/
open Finset
noncomputable section
namespace CST2.StreamCausal
open ProductAverage WorkBudget WorkNumbers TreeFreeze TreeCount
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000

variable {Ω : Type} [Fintype Ω] {r : Profile} {t : ℕ}

/-- Only pre-answer views must remain fixed as the fresh digest varies.
The number of registrations, tree inputs and fresh keys may be random. -/
structure Data (S B D X : Type) [Fintype D] (L : StreamUnion.Log Ω t r) where
  slot : B → Bool → D
  m : Ω → ℕ
  lines : ∀ w, Fin (m w) → Entry S B D
  e : ℕ → Ω ≃ X × D
  U : Ω → ℕ
  P : Ω → ℕ
  R : ∀ w, Registers S D ((L.path w).keys.card + U w)
  size : Fintype.card D = 2^256
  out : ∀ w (i : Fin (m w)), (lines w i).out = (e i.val w).2
  causal : ∀ k, k < t → ∀ x u v,
    let history := fun w => TreeHistory.view (lines w) (R w) k
    history ((e k).symm (x,u)) = history ((e k).symm (x,v))
  hn : ∀ w, (L.path w).keys.card ≤ P w
  hc : ∀ w, m w + P w + U w + (L.path w).work.card ≤ t

variable {S B D X : Type} [DecidableEq S] [DecidableEq D] [Fintype D] [Nonempty D]

def toTrees {L : StreamUnion.Log Ω t r} (A : Data S B D X L) :
    StreamUnion.Trees S B D X L where
  slot := A.slot
  m := A.m
  lines := A.lines
  reg := fun w => first (A.m w) (A.R w)
  e := A.e
  U := A.U
  P := A.P
  size := A.size
  regs := fun w => registration_cap (A.m w) (A.R w)
  out := A.out
  prior := fun k hk x u v => TreeHistory.targets_eq _ _ _ _ A.slot k (A.causal k hk x u v)
  hn := A.hn
  hc := A.hc

variable [Nonempty Ω] [Fintype X]

/-- All authenticated positions can be considered together at no extra
multiplicity cost. The two remaining inputs are the setup estimate and
deterministic coverage of failures by setup, authentication or key events. -/
theorem applied {Y : Type} (L : StreamUnion.Log Ω t r) (A : Data S B D X L)
    (decode : S → List Bool → B → Option Y) (bad setup : Ω → Prop)
    (hr : r ∈ profiles) (ht : 1 ≤ t) (htK : t ≤ 2^128) (hs : prob setup ≤ r.setup)
    (cover : ∀ w, bad w → setup w ∨
      Discrepancy (A.lines w) A.slot (first (A.m w) (A.R w)) decode ∨ ∃ i, L.fail i w) :
    prob bad < (875000001/1000000000)*t/K := by
  apply StreamUnion.applied L (toTrees A) bad setup hr ht htK hs
  intro w hw
  rcases cover w hw with hs | hd | hg
  · exact Or.inl hs
  · exact Or.inr (Or.inl (all_paths (A.lines w) A.slot (first (A.m w) (A.R w)) decode hd))
  · exact Or.inr (Or.inr hg)

/-- Equivalent use from a successful extraction implication on every clean
path, so the caller need not explicitly introduce a union of bad events. -/
theorem clean {Y : Type} (L : StreamUnion.Log Ω t r) (A : Data S B D X L)
    (decode : S → List Bool → B → Option Y) (bad setup : Ω → Prop)
    (hr : r ∈ profiles) (ht : 1 ≤ t) (htK : t ≤ 2^128) (hs : prob setup ≤ r.setup)
    (safe : ∀ w, ¬ setup w →
      (∀ s root route b v, Path (A.lines w) A.slot (A.m w) (s,[]) root route b →
        decode s route b = some v →
        frozen (A.lines w) A.slot (first (A.m w) (A.R w)) (decode s route) s root route = some v) →
      (∀ i, ¬ L.fail i w) → ¬ bad w) :
    prob bad < (875000001/1000000000)*t/K := by
  apply applied L A decode bad setup hr ht htK hs
  intro w hw
  by_cases s : setup w
  · exact Or.inl s
  by_cases g : ∃ i, L.fail i w
  · exact Or.inr (Or.inr g)
  refine Or.inr (Or.inl ?_)
  by_contra h
  apply safe w s _ (fun i hi => g ⟨i,hi⟩) hw
  intro spec root route b v hp hv
  by_contra hh
  exact h ⟨spec,root,route,b,v,hp,hv,hh⟩

end CST2.StreamCausal
#print axioms CST2.StreamCausal.applied
#print axioms CST2.StreamCausal.clean
