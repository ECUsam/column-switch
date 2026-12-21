import FlowLanes
import FlowCodec
import PhaseDeskTyped
import FlowCore

/-! Transport the exact successful length of an actual frame read to
the word decoder of a full independent key coordinate. A rejection run
may end inside its last block, before every residual tape entry. -/
open scoped Classical
noncomputable section
namespace CST2.FlowLanesRead
open FramedKey JointCodec FlowOwner FlowLanes
set_option maxHeartbeats 3200000
set_option maxRecDepth 13000

variable {P R W U : Type} {t n m a : ℕ} [Nonempty (K P R)]
    (l : Label) (labels : GateTape.Labels P (Ordinary R t)) (X B : Type) (k : K P R)
    (e : PadKey.Block ≃ (Fin m → W)) (h : n+1 ≤ KeyWords.size l t (wire labels k))
    (u : FlowCore.Cell l labels X B (idx k))

include h in
theorem space : (n+1)*m ≤ count l labels k * m :=
  Nat.mul_le_mul_right m (h.trans (Nat.le_add_right _ _))

theorem taken :
    LimbCutoff.take (space (m:=m) l labels k h) (words l labels X B k e u) =
      LimbRate.flatten (n+1) e (FlowOwner.read l labels k h u) := by
  funext j
  obtain ⟨⟨i,b⟩,rfl⟩ := (finProdFinEquiv : Fin (n+1) × Fin m ≃ Fin ((n+1)*m)).surjective j
  have he : Fin.castLE (space (m:=m) l labels k h) (finProdFinEquiv (i,b)) =
      finProdFinEquiv (Fin.castAdd (extra l labels k) (Fin.castLE h i),b) := Fin.ext rfl
  rw [LimbCutoff.take,he]
  exact (lookup l labels X B k e u (Fin.castLE h i) b).trans
    (LimbRate.in_order e (FlowOwner.read l labels k h u) i b).symm

variable [Fintype W] [Nonempty W] [Fintype U]
    (schedule : LimbProduct.Schedule W U) (base : U)

def decoder : PhaseDeskTyped.Decoder (FlowCore.Cell l labels X B (idx k)) U :=
  .words (words l labels X B k e) schedule base

theorem accepted {x : U}
    (done : LimbSampling.run ((n+1)*m) (LimbProduct.program schedule)
      (LimbRate.flatten (n+1) e (FlowOwner.read l labels k h u)) = some x) :
    PhaseDeskTyped.accepted (decoder l labels X B k e schedule base) u x := by
  refine ⟨(n+1)*m,space l labels k h,?_⟩
  rw [taken l labels X B k e h u]
  exact done

theorem accepted_cut {x : U} (ha : a ≤ (n+1)*m)
    (done : LimbSampling.run a (LimbProduct.program schedule)
      (LimbCutoff.take ha (LimbRate.flatten (n+1) e (FlowOwner.read l labels k h u))) = some x) :
    PhaseDeskTyped.accepted (decoder l labels X B k e schedule base) u x :=
  accepted l labels X B k e h u schedule base (LimbCutoff.extend ha _ _ x done)

section Bytes
theorem little (d b : ℕ) (size : b*d = 168)
    (i : Fin (n+1)) (j : Fin b) (a : Fin d) :
    LimbRate.digits 256 d
      (words l labels X B k (KeyWords.limbs d b size) u
        (finProdFinEquiv (Fin.castAdd (extra l labels k) (Fin.castLE h i),j))) a =
      FlowOwner.read l labels k h u i (finCongr size (finProdFinEquiv (j,a))) := by
  rw [lookup]
  exact KeyWords.little d b size _ j a

variable [DecidableEq (K P R)] {r : WorkNumbers.Profile}
    (fit : ∀ p, (PadKey.padded l (labels.gate p)).length ≤ t)
    (stage : P → PhaseKeys.StageId r)

theorem challenge (p : P) (hp : n+1 ≤ KeyWords.size l t (wire labels (.inl p)))
    (v : FlowCore.Cell l labels X B (JointCodec.gate p)) :
    ((FlowCodec.codec l labels X B fit stage).challenge p v).1.val =
      readLE (List.ofFn (JointBlock.head (FlowOwner.read l labels (.inl p) hp v 0))) :=
  FlowCodec.challenge l labels X B fit stage p v

end Bytes

theorem accepted_post (p : P) (q : GateReceipt.Receipt)
    (hp : n+1 ≤ KeyWords.size l t
      (wire labels (.inr (.inl (p,q.challenge,q.nonce,q.digest)))))
    (v : FlowCore.Cell l labels X B (JointCodec.post p q)) {x : U}
    (done : LimbSampling.run ((n+1)*m) (LimbProduct.program schedule)
      (LimbRate.flatten (n+1) e
        (FlowOwner.read l labels (.inr (.inl (p,q.challenge,q.nonce,q.digest))) hp v)) = some x) :
    PhaseDeskTyped.accepted
      (decoder l labels X B (.inr (.inl (p,q.challenge,q.nonce,q.digest))) e schedule base) v x :=
  accepted l labels X B _ e hp v schedule base done

end CST2.FlowLanesRead
#print axioms CST2.FlowLanesRead.space
#print axioms CST2.FlowLanesRead.taken
#print axioms CST2.FlowLanesRead.accepted
#print axioms CST2.FlowLanesRead.accepted_cut
#print axioms CST2.FlowLanesRead.little
#print axioms CST2.FlowLanesRead.challenge
#print axioms CST2.FlowLanesRead.accepted_post
