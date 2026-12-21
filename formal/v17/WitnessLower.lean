import WitnessSet
import Greedy
import RankWitness

/-! Actual exceptional points supply all rank constraints for greedy
selection. A single reply witnesses every member of the chosen tuples. -/
open Finset Module
open scoped Classical
noncomputable section
namespace CST2.Witness
open RowSpan Retain Exceptional
set_option maxHeartbeats 1200000

variable {E P V I U Ω G : Type} [Field E] [AddCommGroup V] [Module E V]
  [FiniteDimensional E V] [AddCommGroup U] [Module E U] [Fintype I] [Fintype P]
  {r : P → E} {y : P → V} {D : I → V →ₗ[E] U} {F₀ F₁ : I → U}
  {present : Finset I} {Z T L : ℕ} {S : ℕ → ℕ} {J : ℕ}

theorem admit_rank (h : Data r y D F₀ F₁ present Z T L) (strong : Bool)
    (hs : Schedule S J) {j : ℕ} (hj : 2 ≤ j) (hjJ : j ≤ J)
    {t : Finset P} (hr : Set.InjOn r ↑t) (ht : S j ≤ t.card)
    (hsmall : j < J → finrank E (Submodule.span E
      (doubled r (point r y) '' (t : Set P))) ≤ j)
    (w : Fin j → P) (hw : w ∈ Greedy.tuples E (doubled r (point r y)) t j) :
    w ∈ witnesses r y strong (Fintype.card I) (rate (Fintype.card I) Z T) S J j := by
  obtain ⟨hwt,hli⟩ := Greedy.mem_tuples.mp hw
  apply mem_witnesses.mpr
  refine ⟨hli,?_⟩
  intro hlt
  have h2 : 2 ≤ t.card :=
    hs.first.trans ((hs.inc (show 1 ≤ J by omega) hjJ (show 1 < j by omega)).le.trans ht)
  have hh := h.selected hr h2
  obtain ⟨haug,hord⟩ := Greedy.ranks (point r y) (doubled r (point r y)) (fun _ => rfl)
    w hwt hli (hsmall hlt)
  dsimp only at hh
  rw [haug, ← hord] at hh
  obtain ⟨hd,hdj,hc⟩ := hh
  unfold dim ranks
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hd,hdj⟩,?_⟩
  apply (Nat.cast_le.mpr ht).trans
  cases strong
  · exact hc.trans (weaken h.hZT h.hT (lt_of_lt_of_le (by decide : 0 < 2) hd))
  · exact hc

theorem lower [Fintype Ω] (h : Data r y D F₀ F₁ present Z T L) (strong : Bool)
    (hs : Schedule S J) (fit : Ω → G → P → Prop) (z : Ω) (hz : z ∈ event r fit (S J)) :
    ∃ j ∈ Icc 2 J, WitnessMass.denom S j ≤
      ((witnesses r y strong (Fintype.card I) (rate (Fintype.card I) Z T) S J j).filter
        (linked fit j z)).card := by
  obtain ⟨g,hg⟩ := mem_event.mp hz
  obtain ⟨s,hi,hf,hsize⟩ := representatives r fit z g
  let u := doubled r (point r y)
  have htwo : ∀ t ⊆ s, 2 ≤ t.card → 2 ≤ finrank E (Submodule.span E (u '' (t:Set P))) := by
    intro t hsub ht
    have hh := h.selected (t := t) (hi.mono hsub) ht
    exact hh.1.trans hh.2.1
  obtain ⟨j,hj,hjJ,t,hsub,ht,hsmall,hcount⟩ :=
    Greedy.select E u s S J hs.large hs.zero hs.first hs.inc (hg.trans hsize) htwo
  refine ⟨j, mem_Icc.mpr ⟨hj,hjJ⟩, hcount.trans (card_le_card ?_)⟩
  intro w hw
  refine mem_filter.mpr ⟨admit_rank h strong hs hj hjJ (hi.mono hsub) ht hsmall w hw, g, ?_⟩
  exact fun i => hf _ (hsub ((Greedy.mem_tuples.mp hw).1 i))

end CST2.Witness
#print axioms CST2.Witness.admit_rank
#print axioms CST2.Witness.lower
