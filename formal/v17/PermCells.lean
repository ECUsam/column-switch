import PermOnline
import PermSteps
import OnlineCells

/-! Concrete simulated cells with the current partial permutation at every
node. A positive answer branch uses the new log. Zero-mass branches require
no simulated history. Repeated lookups are deterministic and can be
contracted. Shared random choices do not increment the fresh draw count. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.PermCells
open OnlineLoss OnlineCells PermLog PermOnline
set_option maxHeartbeats 2000000
set_option maxRecDepth 4800

variable {Ω W A : Type} {p t : ℕ}

theorem positive [Fintype A] {s : Finset Ω} {answer : Ω → A} {k : Law A} {a : A}
    (law : splitLaw s answer k) (ha : (child s answer a).Nonempty) : 0 < k.mass a := by
  have pos : 0 < (s.card : ℚ) * k.mass a := by
    rw [← law a]
    exact Nat.cast_pos.mpr (card_pos.mpr ha)
  by_contra h
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_lt.mp h))) pos

variable {R D : Type} [Fintype R] [Fintype D] [Zero R] [Zero D]
  {mix : R → R ≃ R} {G : Log R D}

theorem forward_step (hr : Fintype.card R = 2^1344) (hd : Fintype.card D = 2^256)
    (hp : G.card < t) (ht : t ≤ 2^128) (hg : Good mix G)
    {x y : R × D} (hx : x ∉ G.image Prod.fst)
    (h : 0 < (forward hr hd hp ht hg x).model.mass y) :
    PermSteps.Step mix G x y (insert (x,y) G) := by
  obtain ⟨_,hy,hs⟩ := forward_ok hr hd hp ht hg hx h
  by_cases hl : Reach mix G x.2
  · exact .forward hx hy hl (hs hl)
  · exact .remote hx hy hl

theorem backward_step (hr : Fintype.card R = 2^1344) (hd : Fintype.card D = 2^256)
    (hp : G.card < t) (ht : t ≤ 2^128) (hg : Good mix G)
    {x y : R × D} (hy : y ∉ G.image Prod.snd)
    (h : 0 < (backward hr hd hp ht hg).model.mass x) :
    PermSteps.Step mix G x y (insert (x,y) G) := by
  obtain ⟨hx,hs⟩ := (support hr hd hp ht (valid hr hd hp ht hg (left_card mix hg))
    True x).mp h
  exact .inverse hx hy (hs trivial)

inductive Nodes (mix : R → R ≃ R) (out : Ω → W) (P : Ω → ℕ) (logs : Ω → Log R D) :
    Log R D → {p : ℕ} → Exec W t p → Finset Ω → Prop
  | stop {G : Log R D} {s : Finset Ω} {w : W}
      (ok : ∀ u ∈ s, out u = w ∧ P u = G.card ∧ logs u = G) :
      Nodes mix out P logs G (.stop (t:=t) (p:=G.card) w) s
  | same {G : Log R D} {p : ℕ} {A : Type} [Fintype A] {k : Law A}
      {next : A → Exec W t p} {s : Finset Ω}
      (answer : Ω → A) (law : splitLaw s answer k)
      (branches : ∀ a, (child s answer a).Nonempty →
        Nodes mix out P logs G (next a) (child s answer a)) :
      Nodes mix out P logs G (.same k next) s
  | ask {G : Log R D} {s : Finset Ω}
      (hr : Fintype.card R = 2^1344) (hd : Fintype.card D = 2^256)
      (hp : G.card < t) (ht : t ≤ 2^128) (hg : Good mix G)
      {x : R × D} (hx : x ∉ G.image Prod.fst)
      {next : R × D → Exec W t (G.card+1)} (answer : Ω → R × D)
      (law : splitLaw s answer (forward hr hd hp ht hg x).model)
      (branches : ∀ y, (child s answer y).Nonempty →
        Nodes mix out P logs (insert (x,y) G) (next y) (child s answer y)) :
      Nodes mix out P logs G (.fresh hp (forward hr hd hp ht hg x) next) s
  | invert {G : Log R D} {s : Finset Ω}
      (hr : Fintype.card R = 2^1344) (hd : Fintype.card D = 2^256)
      (hp : G.card < t) (ht : t ≤ 2^128) (hg : Good mix G)
      {y : R × D} (hy : y ∉ G.image Prod.snd)
      {next : R × D → Exec W t (G.card+1)} (answer : Ω → R × D)
      (law : splitLaw s answer (backward hr hd hp ht hg).model)
      (branches : ∀ x, (child s answer x).Nonempty →
        Nodes mix out P logs (insert (x,y) G) (next x) (child s answer x)) :
      Nodes mix out P logs G (.fresh hp (backward hr hd hp ht hg) next) s

variable {out : Ω → W} {P : Ω → ℕ} {logs : Ω → Log R D}
  {d : Exec W t p} {s : Finset Ω}

theorem complete_cell (f : s.Nonempty → Cells out P d s) : Cells out P d s := by
  by_cases h : s.Nonempty
  · exact f h
  · rw [not_nonempty_iff_eq_empty.mp h]
    exact .vacant _

theorem certify (h : Nodes mix out P logs G d s) : Cells out P d s := by
  induction h with
  | stop ok => exact .stop fun u hu => ⟨(ok u hu).1,(ok u hu).2.1⟩
  | same ans law _ ih => exact .same ans law (fun a => complete_cell (ih a))
  | ask _ _ _ _ _ _ ans law _ ih => exact .fresh ans law (fun a => complete_cell (ih a))
  | invert _ _ _ _ _ _ ans law _ ih => exact .fresh ans law (fun a => complete_cell (ih a))

theorem chosen {u : Ω} (hu : u ∈ s) (a : Ω → A) : u ∈ child s a (a u) :=
  mem_filter.mpr ⟨hu,rfl⟩

theorem occupied {u : Ω} (hu : u ∈ s) (a : Ω → A) : (child s a (a u)).Nonempty :=
  ⟨u,chosen hu a⟩

theorem finish (h : Nodes mix out P logs G d s) {H : Log R D}
    (past : PermSteps.Later mix H G) {u : Ω} (hu : u ∈ s) :
    PermSteps.Later mix H (logs u) ∧ P u = (logs u).card := by
  induction h with
  | stop ok =>
    rw [(ok u hu).2.2]
    exact ⟨past,(ok u hu).2.1⟩
  | same ans _ _ ih =>
    exact ih (ans u) ⟨u,chosen hu ans⟩ past (chosen hu ans)
  | ask hr hd hp ht hg hx ans law _ ih =>
    have hn := occupied hu ans
    have st := forward_step hr hd hp ht hg hx (positive law hn)
    exact ih (ans u) hn (.thenStep past st) (chosen hu ans)
  | invert hr hd hp ht hg hy ans law _ ih =>
    have hn := occupied hu ans
    have st := backward_step hr hd hp ht hg hy (positive law hn)
    exact ih (ans u) hn (.thenStep past st) (chosen hu ans)

theorem final_log (h : Nodes mix out P logs G d s) {u : Ω} (hu : u ∈ s) :
    PermSteps.Later mix G (logs u) ∧ P u = (logs u).card :=
  finish h (.refl G) hu

end CST2.PermCells
#print axioms CST2.PermCells.positive
#print axioms CST2.PermCells.forward_step
#print axioms CST2.PermCells.backward_step
#print axioms CST2.PermCells.complete_cell
#print axioms CST2.PermCells.certify
#print axioms CST2.PermCells.chosen
#print axioms CST2.PermCells.occupied
#print axioms CST2.PermCells.finish
#print axioms CST2.PermCells.final_log
