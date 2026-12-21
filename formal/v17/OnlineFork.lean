import OnlineFamily

/-! A certificate for branching based only on prefix rows of the
proposed scripts. A different demand on a shared draw or digest is a
decisive split. Arbitrary raw-frame predicates need not be disjoint. -/
open scoped Classical
noncomputable section
namespace CST2.OnlineFork
open FramedKey JointCodec FlowOwner FlowCore FlowDraw PhaseKeys GateReceipt
open IssueCall FlowSupplyLog WorkNumbers IssueClaim ConcreteTrace
set_option maxHeartbeats 4900000
set_option maxRecDepth 20000

variable {P R D I : Type} {l : Label} {t : ℕ} {r : Profile}
    {labels : GateTape.Labels P (Ordinary R t)} {stage : P → StageId r}

open OnlineAsk OnlineFamily

def precise : Line l labels stage → Prop
  | .frame _ _ _ _ => False
  | _ => True

variable (ops : D → Ask l labels stage) {c d : Line l labels stage}

theorem functional {q : Ask l labels stage} {x : Reply q} (pa : precise c)
    (a : reports q x c) (b : reports q x d) : c = d := by
  cases q with
  | tree => contradiction
  | work => exact a.trans b.symm
  | frame => obtain ⟨_,rfl,_⟩ := a; contradiction
  | draw =>
    obtain ⟨v,hv,rfl⟩ := a
    obtain ⟨z,hz,rfl⟩ := b
    rw [Option.some.inj (hv.symm.trans hz)]

theorem mem {h : Log ops} (a : noted ops h c) :
    IssueCall.key c ∈ OnlineAsk.keys ops h := by
  induction h with
  | nil => contradiction
  | cons e h ih =>
    rcases a with old|⟨_,rep⟩
    · exact List.mem_cons.mpr (.inr (ih old))
    · exact List.mem_cons.mpr (.inl (reported rep))

theorem unique (h : Log ops) (pa : precise c)
    (same : IssueCall.key c = IssueCall.key d) (a : noted ops h c) (b : noted ops h d) :
    c = d := by
  induction h with
  | nil => contradiction
  | cons e h ih =>
    rcases a with ac|⟨fc,rc⟩ <;> rcases b with bd|⟨fd,rd⟩
    · exact ih ac bd
    · exact (fd ((same.trans (reported rd)) ▸ mem ops ac)).elim
    · exact (fc ((same.symm.trans (reported rc)) ▸ mem ops bd)).elim
    · exact functional pa rc rd

variable (xs : I → List (Line l labels stage))

def Separated : Prop :=
  ∀ i j : Slot xs, i.2.val = j.2.val → cmd xs i ≠ cmd xs j →
    ∃ c ∈ (xs i.1).take i.2.val, ∃ d ∈ (xs j.1).take j.2.val,
      precise c ∧ IssueCall.key c = IssueCall.key d ∧ c ≠ d

theorem causal (split : Separated xs) : Causal xs := by
  intro h i j left right
  by_contra diff
  obtain ⟨c,hc,d,hd,pa,eq,ne⟩ := split i j (left.1.trans right.1.symm) diff
  rw [left.1] at hc
  rw [right.1] at hd
  exact ne (unique _ h pa eq (left.2 c hc) (right.2 d hd))

theorem fixed_draw (d : Draw l labels stage Unit) (x y : d.T)
    (e : (⟨d,x⟩ : Probe l labels stage) = ⟨d,y⟩) : x = y := by
  cases e
  rfl

theorem two (d : Draw l labels stage Unit) (value : Bool → d.T)
    (distinct : Function.Injective value) (tail : Bool → Line l labels stage) :
    Causal (fun i : Bool => [Line.draw ⟨d,value i⟩,tail i]) := by
  apply causal
  rintro ⟨i,a⟩ ⟨j,b⟩ eq diff
  change a.val = b.val at eq
  by_cases zero : a.val = 0
  · have az : a = ⟨0,by simp⟩ := Fin.ext zero
    have bz : b = ⟨0,by simp⟩ := Fin.ext (eq.symm.trans zero)
    subst a
    subst b
    exact (diff rfl).elim
  have one : a.val = 1 := by have le := a.isLt; simp at le; omega
  have az : a = ⟨1,by simp⟩ := Fin.ext one
  have bz : b = ⟨1,by simp⟩ := Fin.ext (eq.symm.trans one)
  subst a
  subst b
  have ne : i ≠ j := by intro e; subst j; exact diff rfl
  refine ⟨.draw ⟨d,value i⟩,by simp,.draw ⟨d,value j⟩,by simp,trivial,rfl,?_⟩
  intro e
  have h := Line.draw.inj e
  exact ne (distinct (fixed_draw d _ _ h))

end CST2.OnlineFork
#print axioms CST2.OnlineFork.functional
#print axioms CST2.OnlineFork.mem
#print axioms CST2.OnlineFork.unique
#print axioms CST2.OnlineFork.causal
#print axioms CST2.OnlineFork.fixed_draw
#print axioms CST2.OnlineFork.two
