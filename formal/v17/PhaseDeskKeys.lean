import PhaseDeskRead
import PhaseBuildRead

/-! Feed the checked phases directly from typed visits. The injectivity
requirement is on the five input keys themselves. The first-use times
and all five context alignments are derived. -/
open scoped Classical
noncomputable section
namespace CST2.PhaseDeskKeys
open GatePath PhaseRule PhaseKeys WorkNumbers PhaseDesk PhaseDeskRead
open DrawLaw PhaseBuildRead
set_option maxHeartbeats 3500000
set_option maxRecDepth 7200

variable {J H P : Type} [DecidableEq J] {Y : J → Type} [∀ j, Nonempty (Y j)]
  {r : Profile} {M : FreshOrder.Machine Y H} {s : H} {D : Codec P Y}
  {A : Dispatch H D r} {w : ∀ j, Y j} {t : ℕ}
  {U : Type} [Fintype U] {f : U → Prop} {x : U} {k : J}

def key (h : Read M s D w A t k f x) : Key M s D (desk M s D A t) w t f x where
  use := PhaseDeskRead.use M s D w h.access
  aligned := align M s D w A h

theorem key_at (h : Read M s D w A t k f x) (i : Fin t)
    (seen : M.pick (GateOrder.state M w i.val s) = some k) :
    index M s D w (key h).use ≤ i :=
  no_later M s D w h.access i seen

variable {Z B E : Type} [Fintype Z] [Fintype B] [Fintype E]
  {p : ℕ → Tape Z B E → Prop} {l b c : Tape Z B E → Prop}
  {g : ℕ → Tape Z B E → Prop} {v : Tape Z B E}
  {keys : Fin 5 → J} (distinct : Function.Injective keys)
  (T : Fin 5 → Type) [∀ u, Fintype (T u)] (read : ∀ u, Tape Z B E → T u)
  (position : ∀ u, TapeFees.Read Z B E (T u) u (read u))
  (visits : ∀ u, Read M s D w A t (keys u) (cylinder p l b c g u (read u) v) (read u v))

def five : Five M s D (desk M s D A t) w t p l b c g v where
  use := fun u => (key (visits u)).use
  unique := distinct
  U := T
  finite := fun _ => inferInstance
  read := read
  position := position
  aligned := fun u => (key (visits u)).aligned

include distinct visits position in
theorem indices :
    Function.Injective (fun u => index M s D w ((five distinct T read position visits).use u)) :=
  index_inj M s D w _ (five distinct T read position visits).unique

end CST2.PhaseDeskKeys
#print axioms CST2.PhaseDeskKeys.key_at
#print axioms CST2.PhaseDeskKeys.indices
