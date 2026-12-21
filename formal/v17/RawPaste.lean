import RawBuild

open Finset
open scoped Classical
noncomputable section
namespace CST2.RawPaste
open OnlineCells OnlineLoss PermLog PermProgram PermCells PermCompile PermCompletion
set_option maxHeartbeats 3300000
set_option maxRecDepth 6800

variable {Ω W R D : Type} [Fintype R] [Fintype D] [Zero R] [Zero D]
  {t p : ℕ} {mix : R → R ≃ R} {G : Log R D} {s : Finset Ω}
  {out : Ω → W} {logs : Ω → Log R D}
open RawTrace

theorem agree {z : Program (R × D) W} {out' : Ω → W} {logs' : Ω → Log R D}
    (h : Run mix t out logs G z s)
    (he : ∀ u ∈ s, out' u = out u ∧ logs' u = logs u) :
    Run mix t out' logs' G z s := by
  induction h with
  | done e =>
    exact .done fun u hu => ⟨(he u hu).1.trans (e u hu).1,(he u hu).2.trans (e u hu).2⟩
  | coin ans law _ ih =>
    exact .coin ans law (fun a ha => ih a ha (fun u hu => he u (PermPaste.child_sub hu)))
  | replay e _ ih => exact .replay e (ih he)
  | reverse e _ ih => exact .reverse e (ih he)
  | capped hx hp e =>
    exact .capped hx hp fun u hu => ⟨(he u hu).1.trans (e u hu).1,(he u hu).2.trans (e u hu).2⟩
  | limited hy hp e =>
    exact .limited hy hp fun u hu => ⟨(he u hu).1.trans (e u hu).1,(he u hu).2.trans (e u hu).2⟩
  | ask hr hd hp ht hg hx ans law _ ih =>
    exact .ask hr hd hp ht hg hx ans law
      (fun a ha => ih a ha (fun u hu => he u (PermPaste.child_sub hu)))
  | invert hr hd hp ht hg hy ans law _ ih =>
    exact .invert hr hd hp ht hg hy ans law
      (fun a ha => ih a ha (fun u hu => he u (PermPaste.child_sub hu)))

variable {A : Type}
theorem paste [Nonempty W] [Fintype A]
    {ans : Ω → A} {G : A → Log R D} {next : A → Program (R × D) W}
    (h : ∀ a, (child s ans a).Nonempty → ∃ out : Ω → W, ∃ logs : Ω → Log R D,
      Run mix t out logs (G a) (next a) (child s ans a)) :
    ∃ out : Ω → W, ∃ logs : Ω → Log R D, ∀ a, (child s ans a).Nonempty →
      Run mix t out logs (G a) (next a) (child s ans a) := by
  have all : ∀ a, ∃ out : Ω → W, ∃ logs : Ω → Log R D, (child s ans a).Nonempty →
      Run mix t out logs (G a) (next a) (child s ans a) := by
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


end CST2.RawPaste
#print axioms CST2.RawPaste.agree
#print axioms CST2.RawPaste.paste
