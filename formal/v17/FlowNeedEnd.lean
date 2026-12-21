import FlowNeedBase
import PhaseVisitEnd

/-! Terminal demands stop as soon as a scalar test fires. The challenge
of each ordinary fold updates both vectors for the remaining demands. -/
open scoped Classical
noncomputable section
namespace CST2.FlowNeedEnd
open GatePath FreshOrder WorkNumbers PhaseDesk PhaseDeskRead FlowNeedBase
open ReverseBatch ReverseEnd HonestEnd HonestRun
set_option maxHeartbeats 2500000
set_option maxRecDepth 7200

variable {J : Type} {S S' : Supply J}
variable {E : Type} [Field E] [Fintype E] {n s k T : ℕ}

def Reads (S : Supply J) : (k : ℕ) → Vec E k → Vec E k → List (Packet E) → Prop
  | k+1, x, y, p::ps =>
    One S (accident x y p.g) p.challenge ∧
      (¬accident x y p.g p.challenge →
        Reads S k (fold p.challenge x) (fold p.challenge y) ps)
  | _, _, _, _ => True

def Last (S : Supply J) (a : State E (Vec E k) n) (T : ℕ) (d : Fin s → Fin n)
    (x y : Vec E k) (η : Fin s → E) (ps : List (Packet E)) : Prop :=
  One S (miss a T x) d ∧
    (¬miss a T x d →
      One S (cancel a x d) η ∧
      (¬cancel a x d η → Reads S k x y ps))

theorem ordinary (ext : Extends S S') (k : ℕ) (x y : Vec E k) (ps : List (Packet E))
    (h : Reads S k x y ps) : Reads S' k x y ps := by
  induction k generalizing ps with
  | zero => simp [Reads]
  | succ k ih =>
    cases ps with
    | nil => simp [Reads]
    | cons p ps =>
      rw [Reads] at h ⊢
      exact ⟨one ext h.1,fun no => ih _ _ _ (h.2 no)⟩

theorem mono (ext : Extends S S') {a : State E (Vec E k) n} {d : Fin s → Fin n}
    {x y : Vec E k} {η : Fin s → E} {ps : List (Packet E)}
    (h : Last S a T d x y η ps) :
    Last S' a T d x y η ps :=
  ⟨one ext h.1,fun hm =>
    ⟨one ext (h.2 hm).1,fun hc =>
      ordinary ext _ _ _ _ ((h.2 hm).2 hc)⟩⟩

variable {P H : Type} [DecidableEq J] {Y : J → Type} {r : Profile}
    (M : Machine Y H) (start : H) (D : Codec P Y) (A : Dispatch H D r)
    (w : ∀ j, Y j) (t : ℕ)

def Visit : Supply J := fun k {_} [_] p x => Read M start D w A t k p x

theorem visits (k : ℕ) (x y : Vec E k) (ps : List (Packet E))
    (h : Reads (Visit M start D A w t) k x y ps) :
    PhaseVisitEnd.Reads M start D A w t k x y ps := by
  induction k generalizing ps with
  | zero => simp [PhaseVisitEnd.Reads]
  | succ k ih =>
    cases ps with
    | nil => simp [PhaseVisitEnd.Reads]
    | cons p ps =>
      rw [Reads] at h
      rw [PhaseVisitEnd.Reads]
      exact ⟨h.1,fun no => ih _ _ _ (h.2 no)⟩

theorem compile {a : State E (Vec E k) n} {d : Fin s → Fin n}
    {x y : Vec E k} {η : Fin s → E} {ps : List (Packet E)}
    (h : Last S a T d x y η ps) (ext : Extends S (Visit M start D A w t)) :
    PhaseVisitEnd.Last M start D A w t a T d x y η ps := by
  have out := mono ext h
  exact ⟨out.1,fun hm => ⟨(out.2 hm).1,fun hc =>
    visits M start D A w t _ _ _ _ ((out.2 hm).2 hc)⟩⟩
end CST2.FlowNeedEnd
#print axioms CST2.FlowNeedEnd.ordinary
#print axioms CST2.FlowNeedEnd.mono
#print axioms CST2.FlowNeedEnd.visits
#print axioms CST2.FlowNeedEnd.compile
