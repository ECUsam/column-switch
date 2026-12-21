import AuditBookWire
import JointProgram

/-! The simulator's terminal graph itself yields a debit log. Repeated
queries are deleted and new assignments retain their original order.
Alignment with a particular work and tree schedule is separate. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.AuditBookReplay
open PermPath PermSteps AuditBook AuditBookWire
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

variable {G H : Graph} {x y : Point} {t : ℕ}

structure Walk (G : Graph) where
  graph : ℕ → Graph
  edge : ℕ → Edge
  start : graph 0 = ∅
  next : ∀ k < G.card,
    Step xorRate (graph k) (edge k).1 (edge k).2 (graph (k+1))
  finish : graph G.card = G

theorem size {R D : Type} [Zero R] [Zero D] [Fintype D] {mix : R → R ≃ R}
    {G H : PermLog.Log R D} {x y : R × D} (s : Step mix G x y H) : H = G ∨ H.card = G.card + 1 := by
  have fresh (hx : x ∉ G.image Prod.fst) : (x,y) ∉ G :=
    fun hm => hx (mem_image.mpr ⟨(x,y),hm,rfl⟩)
  cases s with
  | repeatQuery _ => exact Or.inl rfl
  | forward hx _ _ _ | remote hx _ _ | inverse hx _ _ =>
    exact Or.inr (card_insert_of_notMem (fresh hx))

def extend (a : Walk G) (s : Step xorRate G x y H) (size : H.card = G.card + 1) :
    Walk H where
  graph k := if k ≤ G.card then a.graph k else H
  edge k := if k < G.card then a.edge k else (x,y)
  start := by simp [a.start]
  next k hk := by
    by_cases h : k < G.card
    · rw [ite_eq_left h.le,ite_eq_left h,ite_eq_left (show k+1 ≤ G.card from h)]
      exact a.next k h
    · have eq : k = G.card := by omega
      subst k
      simpa [a.finish] using s
  finish := by simp [size]

theorem walk (past : Later xorRate H G) (start : H = ∅) : Nonempty (Walk G) := by
  induction past with
  | refl =>
    subst_vars
    exact ⟨⟨fun _ => ∅,fun _ => (0,0),rfl,by simp,rfl⟩⟩
  | thenStep _ s ih =>
    obtain ⟨a⟩ := ih
    rcases size s with eq|eq
    · rw [eq]
      exact ⟨a⟩
    · exact ⟨extend a s eq⟩

def pay (a : Walk G) (i : Fin t) : Ticket Edge t :=
  if i.val < G.card then insertEdge (a.edge i.val) else idle

def replay (a : Walk G) (cap : G.card ≤ t) : AuditBookWire.Log (pay (t:=t) a) G where
  graph k := a.graph (min k G.card)
  start := by simp [a.start]
  next i := by
    by_cases h : i.val < G.card
    · right
      refine ⟨(a.edge i.val).1,(a.edge i.val).2,?_,?_⟩
      · rw [min_eq_left h.le,min_eq_left (show i.val+1 ≤ G.card from h)]
        exact a.next i.val h
      · simp [pay,h]
    · left
      rw [min_eq_right (by omega : G.card ≤ i.val+1),min_eq_right (by omega : G.card ≤ i.val)]
  finish := by rw [min_eq_right cap,a.finish]

theorem exists_log (past : Later xorRate ∅ G) (cap : G.card ≤ t) :
    ∃ p : Fin t → Ticket Edge t, Nonempty (AuditBookWire.Log p G) := by
  obtain ⟨a⟩ := walk past rfl
  exact ⟨pay a,⟨replay a cap⟩⟩

open ConcreteTrace FramedKey StreamFramed StreamGroup TreeMachine
open JointSpace FramedProfile RawProfile CheckedLog JointProgram

variable {X H₀ S B U K : Type} {l : Label}
    [Fintype X] [Nonempty X] [Nonempty U]
    (plan : TreeProgram.Plan (Private X) H₀ S B digest t)
    (c : Other (Private X) digest t → Query U)
    (ht : t ≤ 2^128) (owner : Address l t → K)

theorem actual (w : executions (Cells plan c ht owner)) :
    ∃ p : Fin t → Ticket Edge t,
      Nonempty (AuditBookWire.Log p (JointProgram.edges plan c ht owner w)) := by
  obtain ⟨past,cap⟩ := (law plan c l ht).times (JointProgram.sample plan c ht owner w)
  exact exists_log past cap

end CST2.AuditBookReplay
#print axioms CST2.AuditBookReplay.size
#print axioms CST2.AuditBookReplay.walk
#print axioms CST2.AuditBookReplay.exists_log
#print axioms CST2.AuditBookReplay.actual
