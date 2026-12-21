import RawPaste
import StreamFramed

open Finset
open scoped Classical
noncomputable section
namespace CST2.StreamPull
open OnlineCells OnlineLoss PermLog PermProgram PermCells PermCompile PermCompletion
set_option maxHeartbeats 3300000
set_option maxRecDepth 6800

variable {Ω W R D : Type} [Fintype R] [Fintype D] [Zero R] [Zero D]
  {t p : ℕ} {mix : R → R ≃ R} {G : Log R D} {s : Finset Ω}
  {out : Ω → W} {logs : Ω → Log R D}
open RawTrace

variable {Δ : Type} [Fintype Δ] (π : Δ → Ω) {d : ℕ}

def pre (s : Finset Ω) : Finset Δ := univ.filter fun w => π w ∈ s

theorem inside {w : Δ} : w ∈ pre π s ↔ π w ∈ s := by simp [pre]

theorem pull {X : Type} (ans : Ω → X) (a : X) :
    child (pre π s) (ans ∘ π) a = pre π (child s ans a) := by
  ext w
  simp only [child,mem_filter,inside,Function.comp_apply]

def Regular (π : Δ → Ω) (d : ℕ) :=
  ∀ a, (univ.filter fun x => π x = a).card = d

theorem size (h : Regular π d) (s : Finset Ω) : (pre π s).card = d*s.card := by
  have e : (pre π s).card = ∑ a ∈ s, (univ.filter fun x => π x = a).card := by
    simp only [pre,card_filter]
    rw [sum_comm (s:=s)]
    exact sum_congr rfl fun x _ => by simp
  rw [e]
  simp only [h _ ,sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm]

theorem split {X : Type} [Fintype X] (h : Regular π d) {ans : Ω → X} {k : Law X}
    (law : splitLaw s ans k) : splitLaw (pre π s) (ans ∘ π) k := by
  intro a
  rw [pull,size π h,size π h,Nat.cast_mul,Nat.cast_mul,law,mul_assoc]

theorem lift (r : Regular π d) {c : Program (R × D) W}
    (h : Run mix t out logs G c s) :
    Run mix t (out ∘ π) (logs ∘ π) G c (pre π s) := by
  have nonempty {X : Type} {ans : Ω → X} {a : X} {s : Finset Ω}
      (hh : (child (pre π s) (ans ∘ π) a).Nonempty) : (child s ans a).Nonempty := by
    rw [pull] at hh
    obtain ⟨w,hw⟩ := hh
    exact ⟨π w,(inside π).mp hw⟩
  induction h with
  | done e => exact .done (fun _ hw => e _ ((inside π).mp hw))
  | coin ans law _ ih =>
    refine .coin (ans ∘ π) (split π r law) ?_
    intro a ha
    rw [pull]
    exact ih a (nonempty ha)
  | replay e _ ih => exact .replay e ih
  | reverse e _ ih => exact .reverse e ih
  | capped hx full e => exact .capped hx full (fun _ hw => e _ ((inside π).mp hw))
  | limited hy full e => exact .limited hy full (fun _ hw => e _ ((inside π).mp hw))
  | ask hr hd hp ht hg hx ans law _ ih =>
    refine .ask hr hd hp ht hg hx (ans ∘ π) (split π r law) ?_
    intro a ha
    rw [pull]
    exact ih a (nonempty ha)
  | invert hr hd hp ht hg hy ans law _ ih =>
    refine .invert hr hd hp ht hg hy (ans ∘ π) (split π r law) ?_
    intro a ha
    rw [pull]
    exact ih a (nonempty ha)

theorem everywhere [Fintype Ω] (r : Regular π d) {c : Program (R × D) W}
    {u : Δ → W} {g : Δ → Log R D} (h : Run mix t out logs G c univ)
    (agree : ∀ x, u x = out (π x) ∧ g x = logs (π x)) :
    Run mix t u g G c univ := by
  have a := lift π r h
  rw [show pre π univ = univ by ext; simp [inside]] at a
  exact RawPaste.agree a (fun x _ => agree x)

end CST2.StreamPull
#print axioms CST2.StreamPull.inside
#print axioms CST2.StreamPull.pull
#print axioms CST2.StreamPull.size
#print axioms CST2.StreamPull.split
#print axioms CST2.StreamPull.lift
#print axioms CST2.StreamPull.everywhere
