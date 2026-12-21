import OnlineAsk

/-! A concrete two-query strategy. The first decoded value chooses
the next question, and parse exhaustion stops. Two feasible values can
produce different follow-up addresses even when all other tape cells
agree. The output function is arbitrary throughout. -/
open scoped Classical
noncomputable section
namespace CST2.OnlineBranch
open FramedKey JointCodec FlowOwner FlowCore FlowDraw PhaseKeys
open WorkNumbers OnlineAsk GateOrder
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

variable {P R I : Type} {l : Label} {t : ℕ} {r : Profile}
    {labels : GateTape.Labels P (Ordinary R t)} {stage : P → StageId r}
    (d : Draw l labels stage Unit) (follow : Bool → Ask l labels stage)
    (select : d.T → Bool)

def ops : Option Bool → Ask l labels stage
  | none => .draw d
  | some b => follow b

def strategy : Choose (ops d follow)
  | [] => some none
  | [⟨none, x⟩] => (x : Option d.T).map (fun v => some (select v))
  | _ => none

def heard (x : Option d.T) : Log (ops d follow) := [⟨none,x⟩]

def debit : ℕ := (PadKey.padded l (wire labels d.k)).length + d.n

variable (out : Log (ops d follow) → List I) [Nonempty (K P R)]
    (X B : Type) (a : ℕ)

abbrev controller := driver (source (ops d follow) (strategy d follow select) out)
abbrev run := machine (controller d follow select out) a X B

def one (u : ℕ) (w : ∀ j, Cell l labels X B j) :=
  state (run d follow select out X B a) w 1 (u,[])

theorem first (u : ℕ) (can : debit d ≤ u) (w : ∀ j, Cell l labels X B j) :
    one d follow select out X B a u w =
    (u - debit d, heard d follow (FlowUse.value X B d (w (idx d.k)))) := by
  let g := controller d follow select out
  let f := heard d follow
  have op : instruction g a (u,[]) =
      FlowLanesMachine.frame l labels d.k d.size d.e d.law d.cap f := by
    unfold instruction
    rw [ite_eq_left (show allowed a u (g.step []) from ⟨can,trivial⟩)]
    rfl
  have hp : (machine g a X B).pick (u,[]) = some (idx d.k) := by
    change position (instruction g a (u,[])) = _
    rw [op]
    rfl
  change state (machine g a X B) w 1 (u,[]) = _
  rw [state,hp]
  exact FlowLanesMachine.step l labels d.k d.size d.e d.law d.cap f
    g a (u,[]) X B (w (idx d.k)) op

def permit (a u : ℕ) (x : d.T) :=
  allowed a (u - debit d) (erase (send (follow (select x))
    (fun y => (⟨some (select x),y⟩ : Event (ops d follow)) :: heard d follow (some x))))

theorem branch (u : ℕ) (can : debit d ≤ u) (w : ∀ j, Cell l labels X B j) (x : d.T)
    (ok : FlowUse.value X B d (w (idx d.k)) = some x)
    (funds : permit d follow select a u x) :
    (run d follow select out X B a).pick (one d follow select out X B a u w) =
      some (addr (follow (select x))) := by
  rw [first d follow select out X B a u can,ok]
  change position (instruction _ _ _) = _
  unfold instruction
  split
  · exact address (follow (select x)) (fun y => (⟨some (select x),y⟩ : Event (ops d follow)) :: heard d follow (some x))
  · rename_i no
    exact (no funds).elim

theorem cutoff (u : ℕ) (can : debit d ≤ u) (w : ∀ j, Cell l labels X B j) (x : d.T)
    (ok : FlowUse.value X B d (w (idx d.k)) = some x)
    (short : ¬ permit d follow select a u x) :
    (run d follow select out X B a).pick (one d follow select out X B a u w) = none := by
  rw [first d follow select out X B a u can,ok]
  apply FlowCore.stops
  unfold instruction
  split
  · rename_i funds
    exact (short funds).elim
  · rfl

theorem exhaust (u : ℕ) (can : debit d ≤ u) (w : ∀ j, Cell l labels X B j)
    (empty : FlowUse.value X B d (w (idx d.k)) = none) :
    (run d follow select out X B a).pick (one d follow select out X B a u w) = none := by
  rw [first d follow select out X B a u can,empty]
  apply FlowCore.stops
  unfold instruction
  split <;> rfl

variable [DecidableEq (K P R)]

/-- Vary just the first answer. No assumption on later answers,
acceptance, emitted records, or a common future schedule. -/
theorem diverge (u : ℕ) (can : debit d ≤ u) (w : ∀ j, Cell l labels X B j)
    (v z : Cell l labels X B (idx d.k)) (x y : d.T)
    (hx : FlowUse.value X B d v = some x) (hy : FlowUse.value X B d z = some y)
    (px : permit d follow select a u x) (py : permit d follow select a u y)
    (ne : addr (follow (select x)) ≠ addr (follow (select y))) :
    (run d follow select out X B a).pick
      (one d follow select out X B a u (Function.update w (idx d.k) v)) ≠
    (run d follow select out X B a).pick
      (one d follow select out X B a u (Function.update w (idx d.k) z)) := by
  rw [branch d follow select out X B a u can _ x (by rw [Function.update_self,hx]) px,
      branch d follow select out X B a u can _ y (by rw [Function.update_self,hy]) py]
  exact fun h => ne (Option.some.inj h)

end CST2.OnlineBranch
#print axioms CST2.OnlineBranch.first
#print axioms CST2.OnlineBranch.branch
#print axioms CST2.OnlineBranch.cutoff
#print axioms CST2.OnlineBranch.exhaust
#print axioms CST2.OnlineBranch.diverge
