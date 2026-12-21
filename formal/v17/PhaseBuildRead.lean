import PhaseHook

/-! One phase read, or the five prescribed coordinates of a switch.
Neither type contains a script, a charge slot, or a failure list. A
switch read must actually read its designated tape coordinate. -/
open scoped Classical
noncomputable section
namespace CST2.PhaseBuildRead
open GatePath GateReceipt FreshOrder WorkNumbers PhaseRule PhaseKeys PhaseHook DrawLaw
set_option maxHeartbeats 2200000
set_option maxRecDepth 7200

variable {J P H : Type} [DecidableEq J] {Y : J → Type} {r : Profile}
    (M : Machine Y H) (s : H) (D : Codec P Y) (A : Desk D r) (w : ∀ j, Y j)

structure Key (t : ℕ) {U : Type} [Fintype U] (f : U → Prop) (x : U) where
  use : Use M s D w t
  aligned : Aligned D A w use.key f x

structure Five (t : ℕ) {Z B E : Type} [Fintype Z] [Fintype B] [Fintype E]
    (p : ℕ → Tape Z B E → Prop) (l b c : Tape Z B E → Prop)
    (f : ℕ → Tape Z B E → Prop) (v : Tape Z B E) where
  use : Fin 5 → Use M s D w t
  unique : Function.Injective (fun u => (use u).key)
  U : Fin 5 → Type
  finite : ∀ u, Fintype (U u)
  read : ∀ u, Tape Z B E → U u
  position : ∀ u, TapeFees.Read Z B E (U u) u (read u)
  aligned : ∀ u, letI := finite u; Aligned D A w (use u).key (cylinder p l b c f u (read u) v) (read u v)

variable {t : ℕ} {xs : List Prop}

theorem scalar {U : Type} [Fintype U] {f : U → Prop} {x : U}
    (key : Nonempty (Key M s D A w t f x))
    (rest : ¬f x → Nonempty (Script M s D A w t xs)) :
    Nonempty (Script M s D A w t (f x :: xs)) := by
  obtain ⟨k⟩ := key
  exact ⟨.scalar f x k.use k.aligned (fun no => Classical.choice (rest no))⟩

theorem switch {Z B E : Type} [Fintype Z] [Fintype B] [Fintype E]
    {p : ℕ → Tape Z B E → Prop} {l b c : Tape Z B E → Prop}
    {f : ℕ → Tape Z B E → Prop} {v : Tape Z B E} {bounds : ℕ → ℚ}
    (hp : Adaptive.PrefixBounds (hist Z B E) p bounds)
    (h : Nonempty (Five M s D A w t p l b c f v))
    (rest : Nonempty (Script M s D A w t xs)) :
    Nonempty (Script M s D A w t (l v :: b v :: c v :: f 1 v :: f 2 v :: f 3 v :: xs)) := by
  obtain ⟨k⟩ := h
  obtain ⟨z⟩ := rest
  let _ := k.finite
  exact ⟨.turn p l b c f bounds hp v k.use k.unique k.U k.read k.aligned z⟩

end CST2.PhaseBuildRead
#print axioms CST2.PhaseBuildRead.scalar
#print axioms CST2.PhaseBuildRead.switch
