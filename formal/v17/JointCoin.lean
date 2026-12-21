import JointFiber

/-! A finite uniform coin followed by the chosen raw program. The
auxiliary product reserves one private seed per branch even when
the seed lengths differ. The rate blocks and private capacity digits
are retained verbatim, including on paths never visited. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.JointCoin
open FramedKey PermPath CheckedLog RawProfile StreamFramed FramedProfile
open OnlineCells RawTrace
set_option maxHeartbeats 3400000
set_option maxRecDepth 7200

variable {I S B U : Type} [Fintype I] {l : Label} {t : ℕ}
  {c : I → Experiment S B U} (law : ∀ i, Sampled l t (c i))

abbrev Bank := ∀ i, Fin (law i).n
abbrev Base (l : Label) (t : ℕ) := Address l t → StreamDraw.Slot PadKey.Block Capacity

def total := Fintype.card (I × Bank law)

def index : Fin (total law) ≃ I × Bank law := (Fintype.equivFin _).symm

def select (w : Sample l t (total law)) : I := (index law w.2).1

def part (i : I) (w : Sample l t (total law)) : Sample l t (law i).n :=
  (w.1,(index law w.2).2 i)

def outer : Sample l t (total law) ≃ I × (Base l t × Bank law) where
  toFun w := (select law w,w.1,(index law w.2).2)
  invFun p := (p.2.1,(index law).symm (p.1,p.2.2))
  left_inv w := Prod.ext rfl ((index law).symm_apply_apply w.2)
  right_inv p := by
    simp only [select,Equiv.apply_symm_apply]

abbrev Tail (i : I) := ∀ j : {j // j ≠ i}, Fin (law j.val).n

def paired (i : I) :
    Sample l t (total law) ≃ (I × Sample l t (law i).n) × Tail law i :=
  ((outer law).trans (Equiv.prodCongr (Equiv.refl _)
    ((Equiv.prodCongr (Equiv.refl _) (Equiv.piSplitAt i (fun j => Fin (law j).n))).trans
      (Equiv.prodAssoc _ _ _).symm))).trans (Equiv.prodAssoc _ _ _).symm

theorem cell (i : I) : JointFiber.Flat (child univ (select law) i)
    (part law i) (Fintype.card (Tail law i)) :=
  JointFiber.selector (part law i) (select law) i (paired law i) (fun _ => rfl)

def result (w : Sample l t (total law)) :=
  (law (select law w)).out (part law (select law w) w)

def graph (w : Sample l t (total law)) :=
  (law (select law w)).graph (part law (select law w) w)

theorem chosen (i : I) :
    Run xorRate t (result law) (graph law) ∅ (c i) (child univ (select law) i) := by
  refine JointFiber.run _ _ (cell law i) (law i).trace ?_
  intro w hw
  have h : select law w = i := (mem_filter.mp hw).2
  subst i
  exact ⟨rfl,rfl⟩

variable [Nonempty I]

theorem positive : 0 < total law :=
  Fintype.card_pos_iff.mpr ⟨Classical.arbitrary I,fun i => ⟨0,(law i).pos⟩⟩

theorem uniform : splitLaw univ (select law) (PermProgram.flat I) := by
  intro i
  have h : (child univ (select law) i).card = Fintype.card (Base l t × Bank law) :=
    FramedLayout.regular (outer law) i
  have hn : 0 < (Fintype.card I : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [h,card_univ,Fintype.card_congr (outer law)]
  conv_rhs => rw [Fintype.card_prod,Nat.cast_mul]
  simp only [PermProgram.flat]
  rw [mul_comm (Fintype.card I:ℚ),mul_assoc,← mul_div_assoc,mul_one,div_self hn.ne',mul_one]

def merge : Sampled l t (.coin (PermProgram.flat I) c) where
  n := total law
  pos := positive law
  out := result law
  graph := graph law
  trace := .coin (select law) (uniform law) (fun i _ => chosen law i)
  times w := (law (select law w)).times (part law (select law w) w)
  read w := (law (select law w)).read (part law (select law w) w)

theorem output (w : Sample l t (merge law).n) :
    (merge law).out w = (law (select law w)).out (part law (select law w) w) := rfl

theorem edges (w : Sample l t (merge law).n) :
    (merge law).graph w = (law (select law w)).graph (part law (select law w) w) := rfl

theorem at_branch (i : I) (w : Sample l t (merge law).n)
    (h : (index law w.2).1 = i) :
    (merge law).out w = (law i).out (part law i w) ∧
    (merge law).graph w = (law i).graph (part law i w) := by
  subst i
  exact ⟨rfl,rfl⟩

end CST2.JointCoin
#print axioms CST2.JointCoin.cell
#print axioms CST2.JointCoin.chosen
#print axioms CST2.JointCoin.positive
#print axioms CST2.JointCoin.uniform
#print axioms CST2.JointCoin.output
#print axioms CST2.JointCoin.edges
#print axioms CST2.JointCoin.at_branch
