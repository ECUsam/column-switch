import FramedLayout

/-! Lift a raw program on a selected cell of a larger uniform tape.
Only the conditional multiplicity on this cell matters. Neither the
answer function nor the lifted program needs to agree off the cell. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.JointFiber
open OnlineCells OnlineLoss PermLog PermProgram RawTrace
set_option maxHeartbeats 3100000
set_option maxRecDepth 7000

variable {Ω Δ W R D I Z : Type} (s : Finset Δ) (π : Δ → Ω)
  {d : ℕ} {u : Finset Ω}

def restrict (u : Finset Ω) := s.filter fun w => π w ∈ u

def Flat (d : ℕ) := ∀ u : Finset Ω, (restrict s π u).card = d * u.card

theorem inside {w : Δ} : w ∈ restrict s π u ↔ w ∈ s ∧ π w ∈ u := mem_filter

theorem split {X : Type} (ans : Ω → X) (a : X) :
    child (restrict s π u) (ans ∘ π) a = restrict s π (child u ans a) := by
  ext w
  simp only [restrict,child,mem_filter,Function.comp_apply,and_assoc]

theorem law {X : Type} [Fintype X] (h : Flat s π d) {ans : Ω → X} {k : Law X}
    (hl : splitLaw u ans k) : splitLaw (restrict s π u) (ans ∘ π) k := by
  intro a
  rw [split,h,h,Nat.cast_mul,Nat.cast_mul,hl,mul_assoc]

theorem selector [Fintype Δ] [Fintype Z] (choose : Δ → I) (i : I)
    (e : Δ ≃ (I × Ω) × Z) (read : ∀ w, (e w).1 = (choose w,π w)) :
    Flat (child univ choose i) π (Fintype.card Z) := by
  intro v
  have equal : restrict (child univ choose i) π v =
      StreamPull.pre (FramedLayout.project e) ({i} ×ˢ v) := by
    ext w
    simp only [restrict,child,mem_filter,mem_univ,true_and,StreamPull.inside,
      FramedLayout.project,read,mem_product,mem_singleton]
  rw [equal,StreamPull.size _ (FramedLayout.regular e),card_product,card_singleton,one_mul]

variable [Fintype R] [Fintype D] [Zero R] [Zero D]
  {t : ℕ} {mix : R → R ≃ R} {G : Log R D} {out : Ω → W} {logs : Ω → Log R D}
  {c : Program (R × D) W}

theorem lift (h : Flat s π d) (run : Run mix t out logs G c u) :
    Run mix t (out ∘ π) (logs ∘ π) G c (restrict s π u) := by
  have occupied {X : Type} {ans : Ω → X} {a : X} {v : Finset Ω}
      (hh : (child (restrict s π v) (ans ∘ π) a).Nonempty) :
      (child v ans a).Nonempty := by
    rw [split] at hh
    obtain ⟨w,hw⟩ := hh
    exact ⟨π w,((inside s π).mp hw).2⟩
  induction run with
  | done e => exact .done (fun _ hw => e _ ((inside s π).mp hw).2)
  | coin ans hl _ ih =>
    refine .coin (ans ∘ π) (law s π h hl) ?_
    intro a ha
    rw [split]
    exact ih a (occupied ha)
  | replay e _ ih => exact .replay e ih
  | reverse e _ ih => exact .reverse e ih
  | capped hx full e =>
    exact .capped hx full (fun _ hw => e _ ((inside s π).mp hw).2)
  | limited hy full e =>
    exact .limited hy full (fun _ hw => e _ ((inside s π).mp hw).2)
  | ask hr hd hp ht hg hx ans hl _ ih =>
    refine .ask hr hd hp ht hg hx (ans ∘ π) (law s π h hl) ?_
    intro a ha
    rw [split]
    exact ih a (occupied ha)
  | invert hr hd hp ht hg hy ans hl _ ih =>
    refine .invert hr hd hp ht hg hy (ans ∘ π) (law s π h hl) ?_
    intro a ha
    rw [split]
    exact ih a (occupied ha)

theorem run [Fintype Ω] (h : Flat s π d) (r : Run mix t out logs G c univ)
    {out' : Δ → W} {logs' : Δ → Log R D}
    (agree : ∀ w ∈ s, out' w = out (π w) ∧ logs' w = logs (π w)) :
    Run mix t out' logs' G c s := by
  have a := lift s π h r
  rw [show restrict s π univ = s by ext; simp [inside]] at a
  exact RawPaste.agree a agree

end CST2.JointFiber
#print axioms CST2.JointFiber.inside
#print axioms CST2.JointFiber.split
#print axioms CST2.JointFiber.law
#print axioms CST2.JointFiber.selector
#print axioms CST2.JointFiber.lift
#print axioms CST2.JointFiber.run
