import TailGroup
import TailScore

/-! Tail lists from exact-size score inequalities. The line group
uses only marked (constant) rows. For a plane the dimension sum pays
b-2 per unit, and marked rows of dimension two pay the difference
(c-1)-2(b-2). A disabled plane phase uses Q = False and v = 1. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.TailCluster
open TailScore TailGroup
set_option maxHeartbeats 2000000

structure Params where
  T : ℕ
  Z : ℕ
  m : ℕ
  b : ℕ
  u : ℕ
  U : ℕ
  c : ℕ
  v : ℕ
  V : ℕ
  J : ℕ
  W : ℕ
  L : ℕ

def extra (p : Params) := p.c-1-2*(p.b-2)

structure Valid (p : Params) : Prop where
  b : 0 < p.b
  c : 0 < p.c
  m : 0 < p.m
  u : 0 < p.u
  v : 0 < p.v
  line : p.U + 0*0 + (p.b-1)*p.Z = p.b*p.T
  plane : p.v = 1 ∨ (2*(p.b-2) ≤ p.c-1 ∧
    p.V + (p.b-2)*p.J + extra p*p.W = p.c*p.T)
  sharp : p.m + p.b*(p.u-1) + p.c*(p.v-1) = p.L

variable {X I : Type} [Fintype I] {hit : X → Finset I} {S : Finset X}
  {P Q : Finset X → Prop} {a J d Z b u T U : ℕ}

def tested (hit : X → Finset I) (P : Finset X → Prop) (S : Finset X)
    (b u a J d Z U : ℕ) : Prop :=
  (∀ g ⊆ S, g.card = b → P g → Nonempty (TailScore.Profile hit g a J d Z)) ∧
  (∀ G, packing P b S G → G.card = u →
    check G (fun g => (touch hit g).card) U)

theorem forbid (hu : 0 < u) (cut : U + a*J + d*Z ≤ b*T)
    (hh : ∀ x ∈ S, T ≤ (hit x).card)
    (h : tested hit P S b u a J d Z U) : excludes P b u S := by
  intro G hg eq
  apply exclude (hu.trans_eq eq.symm) (h.2 G hg eq)
  intro g hm
  obtain ⟨sub,hb,hp⟩ := hg.1 g hm
  obtain ⟨profile⟩ := h.1 g sub hb hp
  exact threshold profile (fun x hx => hh x (sub hx)) (hb.symm ▸ cut)

structure Checked (p : Params) (hit : X → Finset I) (S : Finset X)
    (P Q : Finset X → Prop) : Prop where
  line : tested hit P S p.b p.u 0 0 (p.b-1) p.Z p.U
  plane : ∀ R ⊆ S, sparse P p.b R →
    if p.v = 1 then (∀ g, ¬Q g) else
    tested hit Q R p.c p.v (p.b-2) p.J (extra p) p.W p.V
  rem : ∀ R ⊆ S, R.card = p.m → sparse P p.b R → sparse Q p.c R →
    check R (fun x => (hit x).card) p.T

theorem bound {p : Params} (ok : Valid p) (hh : ∀ x ∈ S, p.T ≤ (hit x).card)
    (h : Checked p hit S P Q) : S.card < p.L := by
  rw [← ok.sharp]
  refine two ok.b ok.c (forbid ok.u ok.line.le hh h.line) (Q:=Q) ?_ ?_
  · intro R sub hs
    have hp := h.plane R sub hs
    by_cases hv : p.v = 1
    · rw [ite_eq_left hv] at hp
      intro G hg eq
      obtain ⟨g,hm⟩ := card_pos.mp (ok.v.trans_eq eq.symm)
      exact hp g (hg.1 g hm).2.2
    · rw [ite_eq_right hv] at hp
      exact forbid ok.v ((ok.plane.resolve_left hv).2.le) (fun x hx => hh x (sub hx)) hp
  · intro R sub eq hP hQ
    exact exclude (ok.m.trans_eq eq.symm) (h.rem R sub eq hP hQ)
      (fun x hx => hh x (sub hx))

end CST2.TailCluster
#print axioms CST2.TailCluster.forbid
#print axioms CST2.TailCluster.bound
