import PhaseDeskKeys
import PhaseBuildEnd

/-! Convert the actual step visits of the ordinary terminal checks
to the local first-use witnesses required by the path compiler. -/
open scoped Classical
noncomputable section
namespace CST2.PhaseVisitEnd
open GatePath GateReceipt FreshOrder WorkNumbers PhaseDesk PhaseDeskRead PhaseBuildRead
open ReverseBatch ReverseEnd HonestEnd HonestRun
set_option maxHeartbeats 2500000
set_option maxRecDepth 7200
variable {J P H : Type} [DecidableEq J] {Y : J → Type} {r : Profile}
    (M : Machine Y H) (start : H) (D : Codec P Y) (A : Dispatch H D r)
    (w : ∀ j, Y j) (t : ℕ)

def One {X : Type} [Fintype X] (f : X → Prop) (x : X) : Prop :=
  ∃ k, Read M start D w A t k f x

theorem key [∀ j, Nonempty (Y j)] {X : Type} [Fintype X] {f : X → Prop} {x : X}
    (h : One M start D A w t f x) :
    Nonempty (Key M start D (desk M start D A t) w t f x) := by
  obtain ⟨_,read⟩ := h
  exact ⟨PhaseDeskKeys.key read⟩

variable {E : Type} [Field E] [Fintype E] {n s k T : ℕ}

def Reads : (k : ℕ) → Vec E k → Vec E k → List (Packet E) → Prop
  | k+1, x, y, p::ps =>
    One M start D A w t (accident x y p.g) p.challenge ∧
      (¬accident x y p.g p.challenge →
        Reads k (fold p.challenge x) (fold p.challenge y) ps)
  | _, _, _, _ => True

def Last (a : State E (Vec E k) n) (T : ℕ) (d : Fin s → Fin n)
    (x y : Vec E k) (η : Fin s → E) (ps : List (Packet E)) : Prop :=
  One M start D A w t (miss a T x) d ∧
    (¬miss a T x d →
      One M start D A w t (cancel a x d) η ∧
      (¬cancel a x d η → Reads M start D A w t k x y ps))

variable [∀ j, Nonempty (Y j)]

theorem ordinary (k : ℕ) (x y : Vec E k) (ps : List (Packet E))
    (h : Reads M start D A w t k x y ps) :
    PhaseBuildEnd.Reads M start D (desk M start D A t) w t k x y ps := by
  induction k generalizing ps with
  | zero => simp [PhaseBuildEnd.Reads]
  | succ k ih =>
    cases ps with
    | nil => simp [PhaseBuildEnd.Reads]
    | cons p ps =>
      rw [Reads] at h
      rw [PhaseBuildEnd.Reads]
      exact ⟨key M start D A w t h.1,fun no => ih _ _ _ (h.2 no)⟩

theorem terminal (a : State E (Vec E k) n) (d : Fin s → Fin n)
    (x y : Vec E k) (η : Fin s → E) (ps : List (Packet E))
    (h : Last M start D A w t a T d x y η ps) :
    PhaseBuildEnd.Last M start D (desk M start D A t) w t a T d x y η ps :=
  ⟨key M start D A w t h.1,fun hm =>
    ⟨key M start D A w t (h.2 hm).1,fun hc =>
      ordinary M start D A w t _ _ _ _ ((h.2 hm).2 hc)⟩⟩
end CST2.PhaseVisitEnd
#print axioms CST2.PhaseVisitEnd.key
#print axioms CST2.PhaseVisitEnd.ordinary
#print axioms CST2.PhaseVisitEnd.terminal
