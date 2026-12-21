import PhaseDeskRead

/-! Totalize a partial state-only parser. The supported profile certifies
that the fallback charge is nonnegative. A successful parse on a fresh
read is enough to determine the complete test on every counterfactual
answer. -/
open scoped Classical
noncomputable section
namespace CST2.PhaseDeskRates
open GatePath GateReceipt PhaseRule PhaseKeys PhaseDeskTyped WorkNumbers PhaseDesk
set_option maxHeartbeats 3400000
set_option maxRecDepth 7200

variable {J P H : Type} {Y : J → Type} {r : Profile} {k : J}
  (D : Codec P Y)

structure Rates (D : Codec P Y) (r : Profile) where
  stage : P → StageId r
  price : ∀ p, D.rate p = tariff (stage p)

theorem nonneg (hr : r ∈ profiles) (a : StageId r) : 0 ≤ (tariff a).1 := by
  cases a with
  | terminal =>
    change 0 ≤ sampling r.last
    rw [← (EndFees.prices hr).2.1]
    exact pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _
  | adjacent o v h =>
    obtain ⟨_,_,_,_,_,_,_,hn,_⟩ := StageFees.verified hr h
    exact hn

theorem ordinary (r : Profile) (hk : D.decode k = .ordinary) : charge D r k = beta r := by
  rw [charge,hk]

theorem gated (A : Rates D r) (p : P) (c : Receipt) (hk : D.decode k = .post p c) :
    charge D r k = (tariff (A.stage p)).1 := by
  simp only [charge,hk,A.price]

theorem last (A : Rates D r) (p : P) (c : Receipt) (hk : D.decode k = .post p c)
    (hp : A.stage p = .terminal) : charge D r k = sampling r.last := by
  rw [gated D A p c hk,hp]
  rfl

theorem fallback (A : Rates D r) (hr : r ∈ profiles) (k : J) : 0 ≤ charge D r k := by
  obtain ⟨_,_,_,hb,_⟩ := WorkNumbers.certificate hr
  unfold charge
  cases D.decode k with
  | post p c =>
    change 0 ≤ (D.rate p).1
    rw [A.price]
    exact nonneg hr _
  | _ => exact hb

abbrev Parser (H : Type) (D : Codec P Y) (r : Profile) :=
  ∀ k, H → Option (Op (Y k) r (charge D r k))

variable (A : Rates D r) (hr : r ∈ profiles) (parser : Parser H D r)

def dispatch : Dispatch H D r where
  stage := A.stage
  price := A.price
  select := fun key state _ => (parser key state).getD (.idle (fallback D A hr key))

variable [DecidableEq J] (M : FreshOrder.Machine Y H) (s : H) {t : ℕ} (w : ∀ j, Y j)

theorem parsed {i : Fin t} (hi : fresh M s w i.val k)
    {o : Op (Y k) r (charge D r k)} (pick : parser k (GateOrder.state M w i.val s) = some o) :
    issuedOp M s D (dispatch D A hr parser) t w k = o := by
  rw [at_step M s D _ t w k i.isLt hi]
  simp only [dispatch,pick,Option.getD_some]

theorem missing {i : Fin t} (hi : fresh M s w i.val k)
    (absent : parser k (GateOrder.state M w i.val s) = none) :
    predicate (issuedOp M s D (dispatch D A hr parser) t w k) = fun _ => False := by
  rw [at_step M s D _ t w k i.isLt hi]
  simp only [dispatch,absent,Option.getD_none,predicate]

theorem read {i : Fin t} (hi : fresh M s w i.val k) (valid : Checked D w k)
    {U : Type} [Fintype U] (d : Decoder (Y k) U) {f : U → Prop} {x : U}
    (cert : Primitive U r f (charge D r k))
    (pick : parser k (GateOrder.state M w i.val s) = some (.test d f cert))
    (hx : accepted d (w k) x) :
    PhaseDeskRead.Read M s D w (dispatch D A hr parser) t k f x :=
  ⟨⟨⟨i,hi.1⟩,valid⟩,d,cert,parsed D A hr parser M s w hi pick,hx⟩

end CST2.PhaseDeskRates
#print axioms CST2.PhaseDeskRates.nonneg
#print axioms CST2.PhaseDeskRates.ordinary
#print axioms CST2.PhaseDeskRates.gated
#print axioms CST2.PhaseDeskRates.last
#print axioms CST2.PhaseDeskRates.fallback
#print axioms CST2.PhaseDeskRates.parsed
#print axioms CST2.PhaseDeskRates.missing
#print axioms CST2.PhaseDeskRates.read
