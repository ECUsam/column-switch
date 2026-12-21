import PermStrategy
import PermSplit
import PermPaste

/-! From a legal adaptive strategy to one finite uniform tape. A common
multiple reserves space for every child that can actually be entered.
Every split, the leaf answer and the final log come from this construction. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.PermGlobal
open OnlineCells OnlineLoss PermLog PermOnline PermCoordinates PermCells PermStrategy
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000

variable {W R D : Type} [Nonempty W] [Fintype R] [Fintype D] [Zero R] [Zero D]
    {t p q : ℕ} {mix : R → R ≃ R} {G : Log R D}

theorem fork {A : Type} [Fintype A] {k : Law A} {next : A → Exec W t q}
    {d : Exec W t p} (g : A → Log R D)
    (sample : Sampled k) (ih : ∀ a, 0 < k.mass a → Capacity mix (g a) (next a))
    (step : ∀ {Ω : Type} {s : Finset Ω} {out : Ω → W} {logs : Ω → Log R D}
      (ans : Ω → A), splitLaw s ans k →
      (∀ a, (child s ans a).Nonempty → Nodes mix out (fun u => (logs u).card)
        logs (g a) (next a) (child s ans a)) →
      Nodes mix out (fun u => (logs u).card) logs G d s) :
    Capacity mix G d := by
  have all : ∀ a, ∃ m : ℕ, 0 < m ∧ (0 < k.mass a → ∀ (Ω : Type) (s : Finset Ω),
      m ∣ s.card → s.Nonempty → ∃ out : Ω → W, ∃ logs : Ω → Log R D,
      Nodes mix out (fun u => (logs u).card) logs (g a) (next a) s) := by
    intro a
    by_cases ha : 0 < k.mass a
    · obtain ⟨m,hm,b⟩ := ih a ha
      exact ⟨m,hm,fun _ => b⟩
    · exact ⟨1,by decide,fun h => (ha h).elim⟩
  choose f hf using all
  obtain ⟨n,hn,cut⟩ := PermSplit.divide sample f (fun a => (hf a).1)
  refine ⟨n,hn,?_⟩
  intro Ω s hs _
  obtain ⟨ans,law,hdiv⟩ := cut Ω s hs
  obtain ⟨out,logs,h⟩ := PermPaste.paste (mix:=mix) (G:=g) (next:=next)
    (s:=s) (ans:=ans) (fun a h => (hf a).2 (positive law h) Ω _ (hdiv a) h)
  exact ⟨out,logs,step ans law h⟩

theorem divisible {d : Exec W t p} (h : Legal mix G d) : Capacity mix G d := by
  induction h with
  | @stop G w =>
    exact ⟨1,by decide,fun _ _ _ _ =>
      ⟨fun _ => w,fun _ => G,.stop (fun _ _ => ⟨rfl,rfl,rfl⟩)⟩⟩
  | @same G p A inst k next _ ih =>
    exact fork (next:=next) (fun _ => G) (PermRational.sampled k) ih (fun ans law b => .same ans law b)
  | @ask G hr hd hp ht hg x hx next _ ih =>
    exact fork (next:=next) (fun y => insert (x,y) G) (sample_forward hr hd hp ht hg x)
      ih (fun ans law b => .ask hr hd hp ht hg hx ans law b)
  | @invert G hr hd hp ht hg y hy next _ ih =>
    exact fork (next:=next) (fun x => insert (x,y) G) (sample_inverse hr hd hp ht hg)
      ih (fun ans law b => .invert hr hd hp ht hg hy ans law b)

theorem uniform {d : Exec W t 0} (h : Legal mix (∅ : Log R D) d) :
    ∃ n : ℕ, 0 < n ∧ ∃ out : Fin n → W, ∃ logs : Fin n → Log R D,
      Nodes mix out (fun u => (logs u).card) logs ∅ d univ ∧
      Matches d out (fun u => (logs u).card) ∧
      (∀ u, PermSteps.Later mix ∅ (logs u)) ∧
      ∀ bad : W → Prop, realProb d bad ≤ ProductAverage.prob (fun u => bad (out u)) +
        (∑ u, WorkBudget.sponge t (logs u).card) / (n:ℚ) := by
  obtain ⟨n,hn,hbuild⟩ := divisible h
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨out,logs,hlog⟩ := hbuild (Fin n) univ (by simp) univ_nonempty
  have m := realize (certify hlog)
  refine ⟨n,hn,out,logs,hlog,m,fun u => (final_log hlog (mem_univ u)).1,?_⟩
  intro bad
  simpa only [Fintype.card_fin] using transfer d out (fun u => (logs u).card) bad m

end CST2.PermGlobal
#print axioms CST2.PermGlobal.fork
#print axioms CST2.PermGlobal.divisible
#print axioms CST2.PermGlobal.uniform
