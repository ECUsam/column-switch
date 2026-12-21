import RawBuild

/-! Reading the accepted-opening record is deterministic. In particular
the reduction never needs equality to a strategy chosen from its law. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.RawRead
open OnlineCells OnlineLoss PermLog PermProgram PermCells PermCompile PermCompletion
set_option maxHeartbeats 3300000
set_option maxRecDepth 6800

variable {Ω W R D : Type} [Fintype R] [Fintype D] [Zero R] [Zero D]
  {t p : ℕ} {mix : R → R ≃ R} {G : Log R D} {s : Finset Ω}
  {out : Ω → W} {logs : Ω → Log R D}

variable {B : Type} (f : W → B)

def read : {p : ℕ} → Exec W t p → Exec B t p
  | _, .stop w => .stop (f w)
  | p, @Exec.same _ _ _ A inst k next => @Exec.same B t p A inst k (fun a => read (next a))
  | p, @Exec.fresh _ _ _ A inst hp k next => @Exec.fresh B t p A inst hp k (fun a => read (next a))

omit [Fintype R] [Fintype D] [Zero R] [Zero D] in
theorem mapped (d : Exec W t p) (g : B → ℕ → ℚ) :
    expect (read f d) true g = expect d true (fun w n => g (f w) n) := by
  induction d with
  | stop w => simp only [read,expect]
  | same k _ ih =>
    rw [read,expect,expect]
    exact congrArg (weighted k) (funext ih)
  | fresh hp k _ ih =>
    rw [read,expect,expect]
    exact congrArg (weighted k.actual) (funext ih)

theorem preserve {P : Ω → ℕ} {d : Exec W t p} (h : Nodes mix out P logs G d s) :
    Nodes mix (f ∘ out) P logs G (read f d) s := by
  induction h with
  | stop e =>
    rw [read]
    exact .stop (fun u hu => ⟨congrArg f (e u hu).1,(e u hu).2⟩)
  | same ans law _ ih =>
    rw [read]
    exact .same ans law ih
  | ask hr hd hp ht hg hx ans law _ ih =>
    rw [read]
    exact .ask hr hd hp ht hg hx ans law ih
  | invert hr hd hp ht hg hy ans law _ ih =>
    rw [read]
    exact .invert hr hd hp ht hg hy ans law ih

theorem terminal [Fintype Ω] {c : Program (R × D) W}
    (h : RawTrace.Run mix t out logs ∅ c univ) :
    ∃ d : Exec B t 0, Nodes mix (f ∘ out) (fun u => (logs u).card) logs ∅ d univ ∧
      ∀ bad : B → Prop, PermBridge.mass t c (fun w => bad (f w)) = realProb d bad := by
  obtain ⟨d,home,eq⟩ := RawBuild.joint h
  refine ⟨read f d,preserve f home,?_⟩
  intro bad
  rw [eq,realProb,realProb,mapped]

end CST2.RawRead
#print axioms CST2.RawRead.mapped
#print axioms CST2.RawRead.preserve
#print axioms CST2.RawRead.terminal
