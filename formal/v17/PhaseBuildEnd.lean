import PhaseBuildRead

/-! The terminal part has one old-index draw, an independent batch
draw and the actual list of scalar folds. Truncate with the very same
structural rule as PathEvents.endTests. Only a successful prefix
requires a next read. -/
open scoped Classical
noncomputable section
namespace CST2.PhaseBuildEnd
open GatePath GateReceipt FreshOrder WorkNumbers PhaseKeys PhaseHook PhaseBuildRead
open ReverseBatch ReverseEnd HonestEnd HonestRun PathEvents
set_option maxHeartbeats 2200000
set_option maxRecDepth 7200
variable {J P H : Type} [DecidableEq J] {Y : J → Type} {r : Profile}
    (M : Machine Y H) (start : H) (D : Codec P Y) (desk : Desk D r)
    (w : ∀ j, Y j) (t : ℕ)

variable {E : Type} [Field E] [Fintype E] {n s k T : ℕ}

def Reads : (k : ℕ) → Vec E k → Vec E k → List (Packet E) → Prop
  | k+1, x, y, p::ps =>
    Nonempty (Key M start D desk w t (accident x y p.g) p.challenge) ∧
      (¬accident x y p.g p.challenge →
        Reads k (fold p.challenge x) (fold p.challenge y) ps)
  | _, _, _, _ => True

theorem ordinary (k : ℕ) (x y : Vec E k) (ps : List (Packet E))
    (h : Reads M start D desk w t k x y ps) :
    Nonempty (Script M start D desk w t (endTests k x y ps)) := by
  induction k generalizing ps with
  | zero =>
    simp [endTests]
    exact ⟨.done⟩
  | succ k ih =>
    cases ps with
    | nil =>
      simp [endTests]
      exact ⟨.done⟩
    | cons p ps =>
      rw [Reads] at h
      rw [endTests]
      exact scalar M start D desk w h.1 fun no => ih _ _ _ (h.2 no)

def Last (a : State E (Vec E k) n) (T : ℕ) (d : Fin s → Fin n)
    (x y : Vec E k) (η : Fin s → E) (ps : List (Packet E)) : Prop :=
  Nonempty (Key M start D desk w t (miss a T x) d) ∧
    (¬miss a T x d →
      Nonempty (Key M start D desk w t (cancel a x d) η) ∧
      (¬cancel a x d η → Reads M start D desk w t k x y ps))

theorem terminal (a : State E (Vec E k) n) (d : Fin s → Fin n)
    (x y : Vec E k) (η : Fin s → E) (ps : List (Packet E))
    (h : Last M start D desk w t a T d x y η ps) :
    Nonempty (Script M start D desk w t
      (miss a T x d :: cancel a x d η :: endTests k x y ps)) :=
  scalar M start D desk w h.1 fun hm =>
    scalar M start D desk w (h.2 hm).1 fun hc =>
      ordinary M start D desk w t _ _ _ _ ((h.2 hm).2 hc)

end CST2.PhaseBuildEnd
#print axioms CST2.PhaseBuildEnd.ordinary
#print axioms CST2.PhaseBuildEnd.terminal
