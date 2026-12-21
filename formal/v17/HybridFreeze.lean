import TreeCount

/-!
Hybrid, Appendix D.3. Deterministic extraction on the chronological
log of distinct non-work-final compression inputs. The parser labels the
first block of each wrapper, the last block and the leaf continuations
separately. The wrapper's first block carries its only slot. Its final
padding block carries none. A link includes the first block of a work
message, but the completed work digest never enters this log.

We assume the local frame labels of a parsed log and a deterministic
slot decoder. We derive chronology from a local provenance check and
fresh targets. No restriction is placed on which paths, siblings or
column positions the verifier selects.
-/
open Finset
open scoped Classical
noncomputable section
namespace CST2.HybridFreeze
open TreeFreeze
set_option maxHeartbeats 800000

inductive Frame (S : Type) where
  | level
  | unused
  | link
  | first (s : S)
  | wrap (s : S)
  | node (a : Address S)
  | leaf (a : Address S)

structure Log (S B D : Type) (m : ℕ) where
  raw : Fin m → D × B
  compress : D × B → D
  frame : Fin m → Frame S
  top : B → D
  slot : B → Bool → D
  starts : Finset D
  birth : S → D → ℕ

variable {S B D V : Type} {m : ℕ}

def link : Frame S → Bool
  | .link | .first _ => true
  | _ => false

def finalRow : Frame S → Bool
  | .node _ | .leaf _ | .wrap _ => true
  | _ => false

def output (L : Log S B D m) (i : Fin m) := L.compress (L.raw i)

/-- Every used raw state originates at an assigned starting state
or at an older, labeled prefix. This local rule permits branching. -/
def Parsed (L : Log S B D m) : Prop :=
  ∀ i, L.frame i = .unused ∨ (L.raw i).1 ∈ L.starts ∨
    ∃ j, j < i ∧ link (L.frame j) ∧ output L j = (L.raw i).1

def position : Frame S → Option (Address S)
  | .node a | .leaf a => some a
  | _ => none

/-- At most one slot at address a per prior raw input. The wrapper
first block is the only row with a slot at the top address. -/
def parent (L : Log S B D m) (j : Fin m) (a : Address S) : Option D :=
  match L.frame j with
  | .first s => if a = (s, []) then some (L.top (L.raw j).2) else none
  | .node b =>
      let x := a.2.headD false
      if a = child b x then some (L.slot (L.raw j).2 x) else none
  | _ => none

/-- Compute a single forbidden value for a prior row. Equality of
addresses takes precedence and is disjoint from parenthood. -/
def prior (L : Log S B D m) (j : Fin m) (r : Frame S) : Option D :=
  if link r then
    if link (L.frame j) then some (output L j)
    else if L.frame j = .unused then some (L.raw j).1 else none
  else if finalRow r then
    if r = L.frame j then some (output L j)
    else (position r).bind (parent L j)
  else none

/-- Local exclusions at each newly reached input. The level allocation
is accounted for separately. The birth clock counts earlier log rows. -/
structure Clean (L : Log S B D m) : Prop where
  old : ∀ j i, j < i → prior L j (L.frame i) ≠ some (output L i)
  start : ∀ i, link (L.frame i) → output L i ∉ L.starts
  reg : ∀ i s, L.frame i = .wrap s → ¬ L.birth s (output L i) ≤ i.val

variable {L : Log S B D m}

theorem separate (ok : Clean L) {j i : Fin m} (hj : j < i)
    (hl : link (L.frame j)) (hi : link (L.frame i)) : output L i ≠ output L j := by
  intro e
  apply ok.old j i hj
  simp [prior,hl,hi,e]

theorem unique_link (ok : Clean L) {i j : Fin m} (hi : link (L.frame i))
    (hj : link (L.frame j)) (eq : output L i = output L j) : i = j := by
  rcases lt_trichotomy i j with lt|e|gt
  · exact False.elim (separate ok lt hi hj eq.symm)
  · exact e
  · exact False.elim (separate ok gt hj hi eq)

/-- A row cannot turn into a valid continuation after an unused query.
The fresh link avoids older link outputs, starts and unused inputs. -/
theorem link_before (parse : Parsed L) (ok : Clean L) {i j : Fin m}
    (hj : link (L.frame j)) (eq : output L j = (L.raw i).1)
    (used : L.frame i ≠ .unused) : j < i := by
  rcases parse i with unused|init|⟨k,lt,hk,he⟩
  · exact False.elim (used unused)
  · exact False.elim (ok.start j hj (eq.symm ▸ init))
  · rwa [unique_link ok hj hk (eq.trans he.symm)]

theorem unused_stays_unused (ok : Clean L) {j i : Fin m} (hj : L.frame j = .unused)
    (lt : j < i) (hi : link (L.frame i)) : output L i ≠ (L.raw j).1 := by
  intro eq
  apply ok.old j i lt
  rw [prior,ite_eq_left hi,hj]
  simp [eq,link]

theorem unique_final (ok : Clean L) {j i : Fin m}
    (hf : finalRow (L.frame i)) (same : L.frame i = L.frame j)
    (eq : output L i = output L j) : i = j := by
  have h : link (L.frame i) = false := by
    cases e : L.frame i <;> simp [e,finalRow,link] at hf ⊢
  rcases lt_trichotomy i j with lt|e|gt
  · exfalso
    apply ok.old i j lt
    simp [prior,← same,← eq,h,hf]
  · exact e
  · exfalso
    apply ok.old j i gt
    simp [prior,← same,← eq,h,hf]

theorem parent_node (L : Log S B D m) {j : Fin m} {a : Address S}
    (hf : L.frame j = .node a) (x : Bool) :
    parent L j (child a x) = some (L.slot (L.raw j).2 x) := by
  simp [parent,hf,child]

theorem slot_before (ok : Clean L) {i j : Fin m} {a : Address S} {d : D}
    (hp : parent L j a = some d) (pos : position (L.frame i) = some a)
    (eq : output L i = d) : i < j := by
  have hf : finalRow (L.frame i) = true ∧ link (L.frame i) = false := by
    cases e : L.frame i <;> simp_all [position,finalRow,link]
  have ne : L.frame i ≠ L.frame j := by
    intro e
    rw [e] at pos
    cases ef : L.frame j with
    | node b =>
      simp [ef,position] at pos
      subst a
      simp [parent,ef] at hp
      exact TreeCount.child_ne b _ hp.1.symm
    | _ => simp [ef,position,parent] at pos hp
  rcases lt_trichotomy i j with lt|e|gt
  · exact lt
  · exact False.elim (ne (congrArg L.frame e))
  · exfalso
    apply ok.old j i gt
    simp [prior,hf.1,hf.2,ne,pos,eq,hp]

end CST2.HybridFreeze
