import FlowLanesSupply

/-! A decoder and the corresponding controller instruction are
compiled from the same typed draw. No parser is supplied separately. -/
open scoped Classical
noncomputable section
namespace CST2.FlowDraw
open FramedKey JointCodec FlowOwner FlowCore WorkNumbers PhaseKeys
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000

variable {P R V U : Type} {l : Label} {t : ℕ} {r : Profile}
    {labels : GateTape.Labels P (Ordinary R t)}

def fee (stage : P → StageId r) (j : J P R t) : ℚ :=
  match FlowCodec.decode j with
  | .post p _ => (tariff (stage p)).1
  | _ => beta r

structure Draw (l : Label) (labels : GateTape.Labels P (Ordinary R t))
    (stage : P → StageId r) (V : Type) where
  k : K P R
  n : ℕ
  size : n+1 ≤ KeyWords.size l t (wire labels k)
  W : Type
  [alphabet : Fintype W]
  [live : Nonempty W]
  T : Type
  [values : Fintype T]
  m : ℕ
  e : PadKey.Block ≃ (Fin m → W)
  law : LimbProduct.Schedule W T
  base : T
  words : ℕ
  cap : words ≤ (n+1)*m
  test : T → Prop
  proof : PhaseRule.Primitive T r test (fee stage (idx (t:=t) k))
  next : Option T → V

attribute [instance] Draw.alphabet Draw.live Draw.values

inductive Action (l : Label) (labels : GateTape.Labels P (Ordinary R t))
    (stage : P → StageId r) (V : Type) where
  | other (o : FlowCore.Op l labels V)
  | draw (d : Draw l labels stage V)

structure Source (l : Label) (labels : GateTape.Labels P (Ordinary R t))
    (stage : P → StageId r) (V U : Type) where
  start : V
  step : V → Action l labels stage V
  output : V → U

variable {stage : P → StageId r} (g : Source l labels stage V U)

def erase : Action l labels stage V → FlowCore.Op l labels V
  | .other o => o
  | .draw d => FlowLanesMachine.frame l labels d.k d.size d.e d.law d.cap d.next

def driver : Driver l labels V U := ⟨fun v => erase (g.step v),g.output,g.start⟩

variable [Nonempty (K P R)] [DecidableEq (K P R)] (X B : Type)
    (fit : ∀ p, (PadKey.padded l (labels.gate p)).length ≤ t)
    (d : Draw l labels stage V)

def test : PhaseDeskTyped.Op (Cell l labels X B (idx d.k)) r
    (charge (FlowCodec.codec l labels X B fit stage) r (idx d.k)) :=
  .test (FlowLanesRead.decoder l labels X B d.k d.e d.law d.base) d.test d.proof

def parser : PhaseDeskRates.Parser (State V) (FlowCodec.codec l labels X B fit stage) r :=
  fun j s => match g.step s.2 with
    | .other _ => none
    | .draw w => if he : idx w.k = j then some (he ▸ test X B fit w) else none

theorem selected (s : State V) (sel : g.step s.2 = .draw d) :
    parser g X B fit (idx d.k) s = some (test X B fit d) := by
  simp [parser,sel]

theorem inactive (s : State V) (j : J P R t) {o : FlowCore.Op l labels V}
    (sel : g.step s.2 = .other o) : parser g X B fit j s = none := by
  simp only [parser,sel]

end CST2.FlowDraw
#print axioms CST2.FlowDraw.selected
#print axioms CST2.FlowDraw.inactive
