import AuditBook
import JointWire

/-! Each permutation step appends one paid edge, reuses an old
edge or leaves the log alone. At the first use of a stream key the
pre-step path and the new query input suffice to recover its trace. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.AuditBookWire
open AuditBook GateReceipt GatePath FreshOrder FramedKey PermPath
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

abbrev Point := PadKey.Block × Capacity
abbrev Edge := Point × Point

variable {t : ℕ} (pay : Fin t → Ticket Edge t) (G : Graph)
structure Log where
  graph : ℕ → Graph
  start : graph 0 = ∅
  next : ∀ i : Fin t, graph (i.val+1) = graph i.val ∨
    ∃ x y, PermSteps.Step xorRate (graph i.val) x y (graph (i.val+1)) ∧ pay i = insertEdge (x,y)
  finish : graph t = G

variable {pay G} (a : Log pay G)

theorem step (i : Fin t) : a.graph i.val ⊆ a.graph (i.val+1) := by
  rcases a.next i with e | ⟨x,y,h,_⟩
  · rw [e]
  · exact (PermSteps.includes _ h).1

theorem debit (i : Fin t) (e : Edge) (he : e ∈ a.graph (i.val+1)) (hn : e ∉ a.graph i.val) :
    pay i = insertEdge e := by
  rcases a.next i with same | ⟨x,y,h,hpay⟩
  · exact (hn (same ▸ he)).elim
  have eq : a.graph (i.val+1) = insert (x,y) (a.graph i.val) ∨
      a.graph (i.val+1) = a.graph i.val := by
    generalize a.graph (i.val+1) = J at h ⊢
    cases h with
    | repeatQuery _ => exact Or.inr rfl
    | _ =>
      left
      ext z
      simp only [mem_insert]
  rcases eq with eq|eq
  · rw [eq] at he
    have ee := (mem_insert.mp he).resolve_right hn
    rw [ee,hpay]
  · exact (hn (eq ▸ he)).elim

def history : History pay G where
  atStep := a.graph
  start := a.start
  stay k hk := step a ⟨k,hk⟩
  add := debit a
  finish := a.finish

def Assigned (i : Fin t) (l : Label) (key : Key) : Prop :=
  ∃ j x y, PermLog.Last xorRate (a.graph i.val) x (PadKey.reversePath l (key,j)) ∧
    (x,y) ∈ a.graph (i.val+1) ∧ (x,y) ∉ a.graph i.val

theorem trace (i : Fin t) (l : Label) (key : Key) (assigned : Assigned a i l key) :
    ∃ j z, PermLog.Trace xorRate G z (PadKey.reversePath l (key,j)) := by
  obtain ⟨j,⟨u,d⟩,y,⟨v,b,p,prev,eq,hp⟩,he,_⟩ := assigned
  refine ⟨j,y,?_⟩
  rw [hp]
  have before : a.graph i.val ⊆ G := earlier pay (history a) i.isLt.le
  have after : a.graph (i.val+1) ⊆ G := earlier pay (history a) i.isLt
  apply PermLog.Trace.step (PermLog.mono xorRate before prev)
  rw [eq]
  exact after he

variable {P R Q H : Type} [DecidableEq Q] {Y : Q → Type}
    (labels : GateTape.Labels P R) (M : Machine Y H) (s : H) (D : Codec P Y)
    (index : Q ↪ GateCodec.Input P R) (x : ∀ j, Y j) (l : Label)

theorem first (kinds : ∀ k, GateCodec.decode (index k) = D.decode k)
    (issue : ∀ (i : Fin t) k, fresh M s x i.val k → stream (D.decode k) →
      Assigned a i l (JointWire.key labels (index k))) :
    IssuedKeys.Seen M s D l (GateTape.message l labels ∘ index) x G
      (JointWire.addr (t:=t) labels M s index x) := by
  apply JointWire.typed labels M s D index x l G kinds
  intro k hk hstream
  obtain ⟨n,nt,hn⟩ := (occurs M s x t k).mp hk
  exact trace a ⟨n,nt⟩ l _ (issue ⟨n,nt⟩ k hn hstream)

end CST2.AuditBookWire
#print axioms CST2.AuditBookWire.step
#print axioms CST2.AuditBookWire.debit
#print axioms CST2.AuditBookWire.trace
#print axioms CST2.AuditBookWire.first
