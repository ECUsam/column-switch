import PermCells

/-! Glue the leaf data of disjoint answer cells. Off-cell values of
the selected local outputs and logs are immaterial. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.PermPaste
open OnlineLoss OnlineCells PermLog PermCells
set_option maxHeartbeats 2000000
set_option maxRecDepth 4800

variable {Ω W A R D : Type} [Fintype R] [Fintype D] [Zero R] [Zero D]
  {mix : R → R ≃ R} {t p : ℕ} {s : Finset Ω}

theorem child_sub {ans : Ω → A} {a : A} {u : Ω} (h : u ∈ child s ans a) : u ∈ s :=
  (mem_filter.mp h).1

theorem agree {out out' : Ω → W} {logs logs' : Ω → Log R D}
    {G : Log R D} {d : Exec W t p}
    (h : Nodes mix out (fun u => (logs u).card) logs G d s)
    (he : ∀ u ∈ s, out' u = out u ∧ logs' u = logs u) :
    Nodes mix out' (fun u => (logs' u).card) logs' G d s := by
  induction h with
  | stop ok =>
    apply Nodes.stop
    intro u hu
    rw [(he u hu).1,(he u hu).2]
    exact ok u hu
  | same ans law _ ih =>
    exact .same ans law (fun a ha => ih a ha (fun u hu => he u (child_sub hu)))
  | ask hr hd hp ht hg hx ans law _ ih =>
    exact .ask hr hd hp ht hg hx ans law
      (fun a ha => ih a ha (fun u hu => he u (child_sub hu)))
  | invert hr hd hp ht hg hy ans law _ ih =>
    exact .invert hr hd hp ht hg hy ans law
      (fun a ha => ih a ha (fun u hu => he u (child_sub hu)))

theorem paste [Nonempty W] [Fintype A]
    {ans : Ω → A} {G : A → Log R D} {next : A → Exec W t p}
    (h : ∀ a, (child s ans a).Nonempty → ∃ out : Ω → W, ∃ logs : Ω → Log R D,
      Nodes mix out (fun u => (logs u).card) logs (G a) (next a) (child s ans a)) :
    ∃ out : Ω → W, ∃ logs : Ω → Log R D, ∀ a, (child s ans a).Nonempty →
      Nodes mix out (fun u => (logs u).card) logs (G a) (next a) (child s ans a) := by
  have all : ∀ a, ∃ out : Ω → W, ∃ logs : Ω → Log R D, (child s ans a).Nonempty →
      Nodes mix out (fun u => (logs u).card) logs (G a) (next a) (child s ans a) := by
    intro a
    by_cases ha : (child s ans a).Nonempty
    · obtain ⟨out,logs,valid⟩ := h a ha
      exact ⟨out,logs,fun _ => valid⟩
    · exact ⟨fun _ => Classical.arbitrary W,fun _ => ∅,fun hn => (ha hn).elim⟩
  choose outs logs ok using all
  refine ⟨fun u => outs (ans u) u, fun u => logs (ans u) u, ?_⟩
  intro a ha
  apply agree (ok a ha)
  intro u hu
  have eq : ans u = a := (mem_filter.mp hu).2
  rw [eq]
  exact ⟨rfl,rfl⟩

end CST2.PermPaste
#print axioms CST2.PermPaste.child_sub
#print axioms CST2.PermPaste.agree
#print axioms CST2.PermPaste.paste
