import PhaseDeskTyped
import PhaseDeskTime

/-! Dispatch is evaluated at the first pre-answer state. The additional
completion supplied to the interpreter excludes the current key. The
same typed instruction and the same test cover all later replays. -/
open scoped Classical
noncomputable section
namespace CST2.PhaseDesk
open GatePath GateReceipt PhaseRule PhaseKeys PhaseDeskTyped PhaseDeskTime
open WorkNumbers PhaseHook
set_option maxHeartbeats 3700000
set_option maxRecDepth 7200

variable {J H P : Type} [DecidableEq J] {Y : J → Type} {r : Profile}

structure Dispatch (H : Type) (D : Codec P Y) (r : Profile) where
  stage : P → StageId r
  price : ∀ p, D.rate p = tariff (stage p)
  select : ∀ k, H → Other Y k → Op (Y k) r (charge D r k)

variable (M : FreshOrder.Machine Y H) (s : H) (D : Codec P Y) (A : Dispatch H D r)
  (t : ℕ) (w : ∀ j, Y j) (k : J)

/-- For untouched keys this uses the initial state. Only a touched
coordinate can appear in a checked request. -/
def issuedOp : Op (Y k) r (charge D r k) :=
  A.select k ((FreshOrder.first M k w t s).getD s) (erase k w)

theorem same_op (y : Y k) :
    issuedOp M s D A t (Function.update w k y) k = issuedOp M s D A t w k := by
  rw [issuedOp,issuedOp,FreshOrder.first_update,independent]

theorem at_step {i : ℕ} (hi : i < t) (h : fresh M s w i k) :
    issuedOp M s D A t w k = A.select k (GateOrder.state M w i s) (erase k w) := by
  rw [issuedOp,at_first M s w hi h]
  rfl

theorem at_use (a : Use M s D w t) :
    issuedOp M s D A t w a.key =
      A.select a.key (GateOrder.state M w (index M s D w a).val s) (erase a.key w) :=
  at_step M s D A t w a.key (index M s D w a).isLt (exact_key M s D w a)

variable [∀ j, Nonempty (Y j)]

def desk : Desk D r where
  stage := A.stage
  price := A.price
  test := fun key ctx =>
    predicate (A.select key ((before M s t key ctx).getD s) ctx)
  law := fun _ _ => PhaseDeskTyped.law _

theorem meaning :
    (desk M s D A t).test k (erase k w) = predicate (issuedOp M s D A t w k) := by
  simp only [desk,issuedOp,before_eq]

theorem resample (y : Y k) :
    challenge D (Function.update w k y) (desk M s D A t) k ↔
      predicate (issuedOp M s D A t w k) y := by
  rw [challenge,independent,Function.update_self,meaning]

variable {U : Type} [Fintype U] {f : U → Prop} {x : U}

theorem aligned (d : Decoder (Y k) U) (cert : Primitive U r f (charge D r k))
    (sel : issuedOp M s D A t w k = .test d f cert)
    (read : accepted d (w k) x) :
    Aligned D (desk M s D A t) w k f x := by
  have h := meaning M s D A t w k
  rw [sel] at h
  cases d with
  | raw e => exact .raw e read h
  | words e p base =>
    obtain ⟨j,hj,hx⟩ := read
    exact .words e p j hj hx h

theorem aligned_raw (e : Y k ≃ U) (cert : Primitive U r f (charge D r k))
    (sel : issuedOp M s D A t w k = .test (.raw e) f cert) (read : e (w k) = x) :
    Aligned D (desk M s D A t) w k f x :=
  aligned M s D A t w k (.raw e) cert sel read

theorem aligned_prefix {W : Type} [Fintype W] [Nonempty W] {n : ℕ}
    (e : Y k ≃ (Fin n → W)) (p : LimbProduct.Schedule W U) (base : U)
    (cert : Primitive U r f (charge D r k))
    (sel : issuedOp M s D A t w k = .test (.words e p base) f cert)
    {j : ℕ} (hj : j ≤ n)
    (read : LimbSampling.run j (LimbProduct.program p) (LimbCutoff.take hj (e (w k))) = some x) :
    Aligned D (desk M s D A t) w k f x :=
  aligned M s D A t w k (.words e p base) cert sel ⟨j,hj,read⟩

end CST2.PhaseDesk
#print axioms CST2.PhaseDesk.same_op
#print axioms CST2.PhaseDesk.at_step
#print axioms CST2.PhaseDesk.at_use
#print axioms CST2.PhaseDesk.meaning
#print axioms CST2.PhaseDesk.resample
#print axioms CST2.PhaseDesk.aligned
#print axioms CST2.PhaseDesk.aligned_raw
#print axioms CST2.PhaseDesk.aligned_prefix
