import StreamAssign
import RawPaste

/-! Auxiliary splits never reindex a registered stream. On rectangular
cells the private tape alone supplies coins, inverse draws and all
queries not extending a registered path. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.StreamFork
open StreamAssign StreamDraw OnlineCells OnlineLoss PermCells PermLog PermCoordinates PermProgram RawTrace
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000

variable {W R D I U : Type} [Fintype R] [Fintype D] [Zero R] [Zero D]
  {t : ℕ} {mix : R → R ≃ R} {G : Log R D} {path : I → List R}
  {s : Finset (World I R D U)}

def Done (mix : R → R ≃ R) (path : I → List R) (t : ℕ) (G : Log R D)
    (d : Program (R × D) W) (s : Finset (World I R D U)) :=
  ∃ out : World I R D U → W, ∃ logs : World I R D U → Log R D,
    Run mix t out logs G d s ∧
    ∀ w ∈ s, ∀ i z, Trace mix (logs w) z (path i) → z.1 = (w.1 i).1

def Ready (mix : R → R ≃ R) (path : I → List R) (t : ℕ) (G : Log R D)
    (d : Program (R × D) W) (n : ℕ) :=
  ∀ (U : Type) (K : Finset (I → Slot R D)) (V : Finset U),
    n ∣ V.card → Record mix path G (K ×ˢ V) → Done mix path t G d (K ×ˢ V)

def Size (mix : R → R ≃ R) (path : I → List R) (t : ℕ) (G : Log R D) (d : Program (R × D) W) :=
  ∃ n : ℕ, 0 < n ∧ Ready mix path t G d n

variable {A : Type} [Fintype A] {k : Law A} {next : A → Program (R × D) W}
  {d : Program (R × D) W} {g : A → Log R D}

theorem choose_sizes (ih : ∀ a, 0 < k.mass a → Size mix path t (g a) (next a)) :
    ∃ f : A → ℕ, ∀ a, 0 < f a ∧
      (0 < k.mass a → Ready mix path t (g a) (next a) (f a)) := by
  have all : ∀ a, ∃ n : ℕ, 0 < n ∧
      (0 < k.mass a → Ready mix path t (g a) (next a) n) := by
    intro a
    by_cases ha : 0 < k.mass a
    · obtain ⟨n,hn,h⟩ := ih a ha
      exact ⟨n,hn,fun _ => h⟩
    · exact ⟨1,by decide,fun h => (ha h).elim⟩
  choose f hf using all
  exact ⟨f,hf⟩

variable [Nonempty W]

omit [Fintype A] in
theorem join (ans : World I R D U → A)
    (h : ∀ a, (child s ans a).Nonempty → Done mix path t (g a) (next a) (child s ans a))
    (step : ∀ {out : World I R D U → W} {logs : World I R D U → Log R D},
      (∀ a, (child s ans a).Nonempty → Run mix t out logs (g a) (next a) (child s ans a)) →
      Run mix t out logs G d s) :
    Done mix path t G d s := by
  have all : ∀ a, ∃ out : World I R D U → W, ∃ logs : World I R D U → Log R D,
      (child s ans a).Nonempty →
      Run mix t out logs (g a) (next a) (child s ans a) ∧
      ∀ w ∈ child s ans a, ∀ i z, Trace mix (logs w) z (path i) → z.1 = (w.1 i).1 := by
    intro a
    by_cases ha : (child s ans a).Nonempty
    · obtain ⟨out,logs,ok⟩ := h a ha
      exact ⟨out,logs,fun _ => ok⟩
    · exact ⟨fun _ => Classical.arbitrary W,fun _ => ∅,fun e => (ha e).elim⟩
  choose out logs ok using all
  refine ⟨fun w => out (ans w) w,fun w => logs (ans w) w,step ?_,?_⟩
  · intro a ha
    apply RawPaste.agree (ok a ha).1
    intro w hw
    rw [(branch hw).2]
    exact ⟨rfl,rfl⟩
  · intro w hw
    exact (ok (ans w) (occupied hw ans)).2 w (chosen hw ans)

omit [Nonempty W] in
theorem right {B X : Type} (K : Finset B) (V : Finset U) (f : U → X) (x : X) :
    child (K ×ˢ V) (fun w => f w.2) x = K ×ˢ child V f x := by
  ext w
  simp [child,and_assoc]

omit [Nonempty W] in
theorem left {B X : Type} (K : Finset B) (V : Finset U) (f : B → X) (x : X) :
    child (K ×ˢ V) (fun w => f w.1) x = child K f x ×ˢ V := by
  ext w
  simp [child,and_right_comm]

omit [Nonempty W] in
theorem right_law {B : Type} {V : Finset U} {f : U → A}
    (K : Finset B) (law : splitLaw V f k) :
    splitLaw (K ×ˢ V) (fun w => f w.2) k := by
  intro a
  rw [right,card_product,card_product,Nat.cast_mul,Nat.cast_mul,law a,mul_assoc]

theorem private_fork (g : A → Log R D)
    (sample : Sampled k) (ih : ∀ a, 0 < k.mass a → Size mix path t (g a) (next a))
    (pres : ∀ a, 0 < k.mass a → G ⊆ g a ∧
      ∀ i z, Trace mix (g a) z (path i) → Trace mix G z (path i))
    (step : ∀ {Ω : Type} {s : Finset Ω} {out : Ω → W} {logs : Ω → Log R D}
      (ans : Ω → A), splitLaw s ans k →
      (∀ a, (child s ans a).Nonempty → Run mix t out logs (g a) (next a) (child s ans a)) →
      Run mix t out logs G d s) :
    Size mix path t G d := by
  obtain ⟨f,hf⟩ := choose_sizes (next:=next) (g:=g) ih
  obtain ⟨n,hn,cut⟩ := PermSplit.divide sample f (fun a => (hf a).1)
  refine ⟨n,hn,?_⟩
  intro U K V hv rec
  obtain ⟨ans,law,hdiv⟩ := cut U V hv
  have hl := right_law K law
  refine join (next:=next) (g:=g) _ ?_ (step _ hl)
  intro a ha
  have pos := positive hl ha
  have h := private_step rec (pres a pos).2 (pres a pos).1 ans a
  rw [right] at h ⊢
  exact (hf a).2 pos U K _ (hdiv a) h

end CST2.StreamFork
#print axioms CST2.StreamFork.choose_sizes
#print axioms CST2.StreamFork.join
#print axioms CST2.StreamFork.right
#print axioms CST2.StreamFork.left
#print axioms CST2.StreamFork.right_law
#print axioms CST2.StreamFork.private_fork
