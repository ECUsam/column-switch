import HeadFees
import EndFees
import ProtocolCharge

/-! Insert the two head positions and all terminal positions in a route.
For each selected scalar trigger the good-prefix condition exposes the
corresponding one-draw fee at the very same slot. -/
open scoped Classical
noncomputable section
namespace CST2.EdgeRoute
open Tensor Coordinates CST2.Bind Head PathOpening WorkNumbers ProtocolCharge TapeFees ProtocolPath
open ReverseBatch HonestRun
set_option maxHeartbeats 2500000
set_option maxRecDepth 6700

variable {t : ℕ} {xs : List Prop}

def push (p : Prop) (u : Fin t) (r : Route t xs) : Route t (p :: xs) :=
  .push (.one p u) r

theorem next (p : Prop) (u : Fin t) (r : Route t xs) (i : Fin t) :
    first (push p u r) i ↔ (u = i ∧ p) ∨ (¬p ∧ first r i) := by
  change ((u = i ∧ p) ∨ ((∀ j, ¬(u = j ∧ p)) ∧ first r i)) ↔ _
  have h : (∀ j, ¬(u = j ∧ p)) ↔ ¬p :=
    ⟨fun a b => a u ⟨rfl,b⟩,fun a _ b => a b.2⟩
  rw [h]

section Start
variable {F K C : Type} [Field F] [Field K] [Algebra F K]
  [Fintype F] [Fintype K] [Fintype C] {a b : ℕ} (o : Transcript F K C a b)
  (u v : Fin t) (rest : Route t (PathEvents.events o.tail))

def start : Route t (entries o) :=
  push (¬Valid K o.D o.Y o.T o.m o.z) u
    (push (o.w ∈ sampleFailures o.D o.Y o.T o.q₀ o.q) v rest)

theorem start_first (r : Profile) (h : HeadFees.Fits o r) (hl : setupOK o)
    (ha : (opening o).accept) (i : Fin t) :
    first (start o u v rest) i ↔
      (u = i ∧ (HeadFees.anchor o r h hl).test o.z ∧ (HeadFees.anchor o r h hl).amount ≤ beta r) ∨
      (∃ hz, let f := HeadFees.projection o r h hl hz ha.2.1
             (v = i ∧ f.test o.w ∧ f.amount ≤ beta r) ∨ (¬f.test o.w ∧ first rest i)) := by
  obtain ⟨h₁,h₂,_⟩ := HeadFees.head o r h hl ha
  have he := next (¬Valid K o.D o.Y o.T o.m o.z) u
    (push (o.w ∈ sampleFailures o.D o.Y o.T o.q₀ o.q) v rest) i
  rw [next (o.w ∈ sampleFailures o.D o.Y o.T o.q₀ o.q) v rest] at he
  refine he.trans ?_
  constructor
  · rintro (⟨hu,hb⟩|⟨hg,hp⟩)
    · exact .inl ⟨hu,hb,h₁⟩
    · have hz := of_not_not hg
      refine .inr ⟨hz,?_⟩
      rcases hp with ⟨hv,hf⟩|hf
      · exact .inl ⟨hv,hf,h₂ hz⟩
      · exact .inr hf
  · rintro (⟨hu,hb,_⟩|⟨hz,hp⟩)
    · exact .inl ⟨hu,hb⟩
    · refine .inr ⟨not_not.mpr hz,?_⟩
      rcases hp with ⟨hv,hf,_⟩|hf
      · exact .inl ⟨hv,hf⟩
      · exact .inr hf

end Start

variable {E : Type} [Field E] [Fintype E]

def positions : (l : List (Fee E × E)) → (ℕ → Fin t) →
    Route t (l.map (fun z => z.1.test z.2))
  | [],_ => .done
  | z::l,slot => push (z.1.test z.2) (slot 0) (positions l (fun j => slot (j+1)))

omit [Field E] in
theorem position (l : List (Fee E × E)) (slot : ℕ → Fin t) (i : Fin t)
    (h : first (positions l slot) i) :
    ∃ j : Fin l.length, slot j.val = i ∧ (l.get j).1.test (l.get j).2 := by
  induction l generalizing slot with
  | nil => exact False.elim h
  | cons z l ih =>
    rw [positions,next] at h
    rcases h with h | ⟨_,h⟩
    · exact ⟨⟨0,by simp⟩,h⟩
    · obtain ⟨j,hj,he⟩ := ih _ h
      exact ⟨j.succ,hj,he⟩

theorem finish {k n s T : ℕ} (a : State E (Vec E k) n) (d : Fin s → Fin n)
    (x w : Vec E k) (η : Fin s → E) (ν : E) (z : Word E k) (fs : List (Packet E))
    (wire : ReverseEnd.total a x d η = HonestBatch.dot w x - ν)
    {r : Profile} (hr : r ∈ profiles) (hq : Fintype.card E = q r ^ 3)
    (hn : n = r.last.n) (hs : s = r.last.s) (ht : T = r.last.T)
    (ha : (program (Path.last (T:=T) a d x w η ν z fs wire)).accept)
    (u v : Fin t) (slot : ℕ → Fin t) :
    let f := EndFees.sample a x hr hn hs ht
    let b := EndFees.cancel a x d
    let l := EndFees.rounds k x w fs
    ∃ p : Route t (PathEvents.events (Path.last (T:=T) a d x w η ν z fs wire)),
      ∀ i, first p i →
      (u = i ∧ f.test d ∧ f.amount = sampling r.last ∧ f.amount ≤ xi r ∧ f.amount * (r.last.g:ℚ) / ((2^64:ℕ):ℚ) ≤ alpha r) ∨
      (v = i ∧ b.test η ∧ b.amount ≤ beta r) ∨
      (∃ j : Fin l.length, slot j.val = i ∧ (l.get j).1.test (l.get j).2 ∧
        (l.get j).1.amount ≤ beta r) := by
  intro f b l
  obtain ⟨h₁,h₂,h₃,h₄,he⟩ := EndFees.terminal a d x w η ν z fs wire hr hq hn hs ht ha
  rw [he]
  refine ⟨push (f.test d) u (push (b.test η) v (positions l slot)),?_⟩
  intro i h
  rw [next,next] at h
  rcases h with ⟨hu,h⟩|⟨_,⟨hv,h⟩|⟨_,h⟩⟩
  · exact .inl ⟨hu,h,rfl,h₁,h₂⟩
  · exact .inr (.inl ⟨hv,h,h₃⟩)
  · obtain ⟨j,hj,hf⟩ := position l slot i h
    exact .inr (.inr ⟨j,hj,hf,h₄ _ (List.get_mem l j)⟩)

end CST2.EdgeRoute
#print axioms CST2.EdgeRoute.next
#print axioms CST2.EdgeRoute.start_first
#print axioms CST2.EdgeRoute.position
#print axioms CST2.EdgeRoute.finish
