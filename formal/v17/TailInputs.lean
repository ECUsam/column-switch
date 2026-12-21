import TailLine
import TailTables

/-! Interface for independent scalar setup certificates. The entropy
checks are needed only at the specified witness sizes. Plane evidence
names the rows of class dimension one and two. In particular it does
not assume the touch bound or a list length conclusion. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.TailInputs
open TailLine TailScore TailGroup TailCluster CodeProject CodeRank
set_option maxHeartbeats 2200000

variable {I J F : Type} [Field F]

def classes (p : Params) (hit : (J → F) → Finset I) (g : Finset (J → F)) : Prop :=
  ∃ A B : Finset I, B.card ≤ p.W ∧ A.card + 2*B.card ≤ p.J ∧
    (∀ i ∈ A, collinear F (g.filter fun x => i ∈ hit x)) ∧
    (∀ i ∉ A, i ∉ B → TailScore.load hit g i ≤ 1)

structure Inputs (p : Params) (hit : (J → F) → Finset I) (S : Finset (J → F))
    (Q : Finset (J → F) → Prop) : Prop where
  line : ∀ G, packing (collinear F) p.b S G → G.card = p.u →
    check G (fun g => (touch hit g).card) p.U
  plane : if p.v = 1 then (∀ g, ¬Q g) else
    ∀ R ⊆ S, sparse (collinear F) p.b R →
      (∀ g ⊆ R, g.card = p.c → Q g → classes p hit g) ∧
      (∀ G, packing Q p.c R G → G.card = p.v →
        check G (fun g => (touch hit g).card) p.V)
  rem : ∀ R ⊆ S, R.card = p.m → sparse (collinear F) p.b R → sparse Q p.c R →
    check R (fun x => (hit x).card) p.T

variable [Fintype I] [Fintype J] {p : Params} {D : I → J → F}

theorem reduce {S : Finset (J → F)} {Q : Finset (J → F) → Prop} {y : I → F}
    (hz : scalarZeros D p.Z) (h : Inputs p (hits D (fun _ => True) y) S Q) :
    Checked p (hits D (fun _ => True) y) S (collinear F) Q := by
  refine ⟨⟨fun _ _ hc hl => profile hz y hc hl,h.line⟩,?_,h.rem⟩
  intro R sub hs
  have hp := h.plane
  by_cases hv : p.v = 1
  · rw [ite_eq_left hv] at hp ⊢
    exact hp
  · rw [ite_eq_right hv] at hp ⊢
    obtain ⟨groups,score⟩ := hp R sub hs
    refine ⟨?_,score⟩
    intro g hg hc hq
    obtain ⟨A,B,hb,hj,ha,one⟩ := groups g hg hc hq
    exact TailRows.plane A B hc hb hj
      (fun i hi => thin_class _ i hg hs (ha i hi)) one

variable [Fintype F]

theorem simultaneous (K C : Type) [Field K] [Algebra F K] [Fintype K] [Fintype C]
    (ok : TailTables.checked p) (hq : 2013265921^2 ≤ Fintype.card F)
    (hz : scalarZeros D p.Z) (scores : ∀ y : I → F, ∃ Q,
      Inputs p (hits D (fun _ => True) y) (candidates D (fun _ => True) y p.T) Q) :
    CodeSimultaneous.bounds D (C → K) p.Z p.T p.L := by
  apply TailTables.all_widths K C ok hq hz
  intro y
  obtain ⟨Q,h⟩ := scores y
  exact ⟨collinear F,Q,reduce hz h⟩

end CST2.TailInputs
#print axioms CST2.TailInputs.reduce
#print axioms CST2.TailInputs.simultaneous
