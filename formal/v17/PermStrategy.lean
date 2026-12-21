import PermRational

/-! Legal simulated query trees before choosing any underlying probability
space. The unused-output law still determines all real-only continuations.
There is no obligation to fabricate a simulated log off its support. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.PermStrategy
open OnlineCells OnlineLoss PermLog PermOnline PermCoordinates PermCells
set_option maxHeartbeats 2000000
set_option maxRecDepth 4800

variable {W R D : Type} [Fintype R] [Fintype D] [Zero R] [Zero D]
    {t p : ℕ} {mix : R → R ≃ R} {G : Log R D}

inductive Legal (mix : R → R ≃ R) :
    Log R D → {p : ℕ} → Exec W t p → Prop
  | stop {G : Log R D} (w : W) :
      Legal mix G (.stop (t:=t) (p:=G.card) w)
  | same {G : Log R D} {p : ℕ} {A : Type} [Fintype A] {k : Law A}
      {next : A → Exec W t p}
      (branches : ∀ a, 0 < k.mass a → Legal mix G (next a)) :
      Legal mix G (.same k next)
  | ask {G : Log R D}
      (hr : Fintype.card R = 2^1344) (hd : Fintype.card D = 2^256)
      (hp : G.card < t) (ht : t ≤ 2^128) (hg : Good mix G)
      {x : R × D} (hx : x ∉ G.image Prod.fst)
      {next : R × D → Exec W t (G.card+1)}
      (branches : ∀ y, 0 < (forward hr hd hp ht hg x).model.mass y →
        Legal mix (insert (x,y) G) (next y)) :
      Legal mix G (.fresh hp (forward hr hd hp ht hg x) next)
  | invert {G : Log R D}
      (hr : Fintype.card R = 2^1344) (hd : Fintype.card D = 2^256)
      (hp : G.card < t) (ht : t ≤ 2^128) (hg : Good mix G)
      {y : R × D} (hy : y ∉ G.image Prod.snd)
      {next : R × D → Exec W t (G.card+1)}
      (branches : ∀ x, 0 < (backward hr hd hp ht hg).model.mass x →
        Legal mix (insert (x,y) G) (next x)) :
      Legal mix G (.fresh hp (backward hr hd hp ht hg) next)

def Capacity (mix : R → R ≃ R) (G : Log R D) (d : Exec W t p) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∀ (Ω : Type) (s : Finset Ω), n ∣ s.card →
    s.Nonempty → ∃ out : Ω → W, ∃ logs : Ω → Log R D,
    Nodes mix out (fun u => (logs u).card) logs G d s

theorem index {d : Exec W t p} (h : Legal mix G d) : p = G.card := by
  induction h with
  | stop => rfl
  | @same G p A inst k next _ ih =>
    obtain ⟨n,hn,u,law⟩ := PermRational.sampled k
    exact ih (u ⟨0,hn⟩) (positive law (occupied (mem_univ ⟨0,hn⟩) u))
  | ask => rfl
  | invert => rfl

end CST2.PermStrategy
#print axioms CST2.PermStrategy.index
