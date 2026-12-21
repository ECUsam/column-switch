import CodeProject

/-! C.5 and D. Extract actual disjoint groups, then trim any
hypothetical excess to a witness of the exact size tested by entropy.
The second extraction takes place inside a line-sparse set. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.TailGroup
set_option maxHeartbeats 1700000

variable {X : Type} {P Q : Finset X → Prop} {S R : Finset X}
  {b c m u v : ℕ} {G : Finset (Finset X)}

def sparse (P : Finset X → Prop) (b : ℕ) (S : Finset X) : Prop :=
  ∀ g ⊆ S, g.card = b → ¬ P g

def packing (P : Finset X → Prop) (b : ℕ) (S : Finset X) (G : Finset (Finset X)) : Prop :=
  (∀ g ∈ G, g ⊆ S ∧ g.card = b ∧ P g) ∧
  (∀ g ∈ G, ∀ h ∈ G, g ≠ h → Disjoint g h)

theorem thin (hs : sparse P b S) (hr : R ⊆ S) : sparse P b R :=
  fun g hg => hs g (hg.trans hr)

theorem extract (S : Finset X) (P : Finset X → Prop) (hb : 0 < b) :
    ∃ G R, packing P b S G ∧ R ⊆ S ∧ sparse P b R ∧
      S.card = R.card + b * G.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : sparse P b S
    · exact ⟨∅,S,by simp [packing],Subset.rfl,hs,by simp⟩
    unfold sparse at hs
    push Not at hs
    obtain ⟨g,hg,hc,hp⟩ := hs
    obtain ⟨x,hx⟩ := card_pos.mp (hb.trans_eq hc.symm)
    have lt : S \ g ⊂ S := ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (hg hx))).2 hx⟩
    obtain ⟨G,R,⟨mem,dist⟩,hr,small,eq⟩ := ih (S \ g) lt
    have fresh : g ∉ G := fun h => (mem_sdiff.mp ((mem g h).1 hx)).2 hx
    have dis (a) (ha : a ∈ G) : Disjoint g a := by
      exact disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp ((mem a ha).1 h2)).2 h1
    refine ⟨insert g G,R,⟨?_,?_⟩,hr.trans sdiff_subset,small,?_⟩
    · intro a ha
      rcases mem_insert.mp ha with rfl|h
      · exact ⟨hg,hc,hp⟩
      · exact ⟨(mem a h).1.trans sdiff_subset,(mem a h).2⟩
    · intro a ha d hd ne
      rcases mem_insert.mp ha with rfl|haG <;> rcases mem_insert.mp hd with rfl|hdG
      · exact (ne rfl).elim
      · exact dis _ hdG
      · exact (dis _ haG).symm
      · exact dist _ haG _ hdG ne
    · rw [card_insert_of_notMem fresh,Nat.mul_succ,← Nat.add_assoc,← eq,← hc]
      exact (card_sdiff_add_card_eq_card hg).symm

def excludes (P : Finset X → Prop) (b u : ℕ) (S : Finset X) : Prop :=
  ∀ G, packing P b S G → G.card = u → False

theorem cap (h : excludes P b u S) (hg : packing P b S G) : G.card < u := by
  by_contra! hu
  obtain ⟨B,hB,hc⟩ := exists_subset_card_eq hu
  exact h B ⟨fun g hm => hg.1 g (hB hm),
    fun g hm d hd => hg.2 g (hB hm) d (hB hd)⟩ hc

theorem layer (hb : 0 < b) (h : excludes P b u S)
    (small : ∀ R ⊆ S, sparse P b R → R.card < m) :
    S.card < m + b*(u-1) := by
  obtain ⟨G,R,hg,hr,hs,eq⟩ := extract S P hb
  rw [eq]
  exact Nat.add_lt_add_of_lt_of_le (small R hr hs)
    (Nat.mul_le_mul_left b (Nat.le_pred_of_lt (cap h hg)))

theorem one (hb : 0 < b) (line : excludes P b u S)
    (rem : ∀ R ⊆ S, R.card = m → sparse P b R → False) :
    S.card < m + b*(u-1) := by
  refine layer hb line ?_
  intro R hr hs
  by_contra! hm
  obtain ⟨B,hB,eq⟩ := exists_subset_card_eq hm
  exact rem B (hB.trans hr) eq (thin hs hB)

theorem two (hb : 0 < b) (hc : 0 < c) (line : excludes P b u S)
    (plane : ∀ R ⊆ S, sparse P b R → excludes Q c v R)
    (rem : ∀ R ⊆ S, R.card = m → sparse P b R → sparse Q c R → False) :
    S.card < m + b*(u-1) + c*(v-1) := by
  rw [Nat.add_right_comm]
  refine layer hb line ?_
  intro R hr hs
  refine one hc (plane R hr hs) ?_
  exact fun B sub eq h => rem B (sub.trans hr) eq (thin hs sub) h

end CST2.TailGroup
#print axioms CST2.TailGroup.thin
#print axioms CST2.TailGroup.extract
#print axioms CST2.TailGroup.cap
#print axioms CST2.TailGroup.layer
#print axioms CST2.TailGroup.one
#print axioms CST2.TailGroup.two
