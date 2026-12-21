import FlowOwner
import JointSelect
import Mathlib.Data.Fin.Tuple.Basic

/-! Put a stream's own squeeze blocks first, preserving their order.
If this coordinate also stores unmatched tape entries, reindex those
as a suffix. No parser needs to observe that suffix, and dropping it
is not needed to transport the full uniform product. -/
open scoped Classical
noncomputable section
namespace CST2.FlowLanes
open FramedKey StreamFramed JointCodec FlowOwner
set_option maxHeartbeats 3300000
set_option maxRecDepth 12500

variable {P R W : Type} {t m : ℕ} [Nonempty (K P R)]
    (l : Label) (labels : GateTape.Labels P (Ordinary R t)) (X B : Type) (k : K P R)

abbrev Lane := StreamGroup.Cell (JointSpace.group (owner l labels)) (idx k)
abbrev Extra := {a : Lane l labels k // a ∉ Set.range (cell l labels k)}

def extra := Fintype.card (Extra l labels k)
abbrev count := KeyWords.size l t (wire labels k) + extra l labels k

theorem own (away : k ≠ Classical.arbitrary (K P R)) :
    KeyWords.Own (JointSpace.group (owner l labels)) (idx k) (wire labels k) := by
  intro a
  constructor
  · intro h
    have hk : owner l labels a = k := idx_injective (t:=t) h
    by_cases he : ∃ j, wire labels j = a.val.1
    · obtain ⟨j,hj⟩ := he
      have e := (own_key l labels j a hj.symm).symm.trans hk
      exact hj.symm.trans (congrArg (wire labels) e)
    · rw [owner,dite_eq_right he] at hk
      exact (away hk.symm).elim
  · intro h
    unfold JointSpace.group
    rw [own_key l labels k a h]
    rfl

theorem extra_zero (away : k ≠ Classical.arbitrary (K P R)) : extra l labels k = 0 := by
  apply Fintype.card_eq_zero_iff.mpr
  refine ⟨fun a => a.property ?_⟩
  obtain ⟨i,hi⟩ := (JointSelect.addr_range l t (wire labels k) a.val.val).mpr
    ((own l labels k away a.val.val).mp a.val.property)
  exact ⟨i,Subtype.ext hi⟩

theorem exact_count (away : k ≠ Classical.arbitrary (K P R)) :
    count l labels k = KeyWords.size l t (wire labels k) := by
  rw [count,extra_zero l labels k away,Nat.add_zero]

def coordinate : JointSpace.Y (owner l labels) X B (idx k) ≃ (Lane l labels k → PadKey.Block) where
  toFun u := u.1
  invFun v := (v,())
  left_inv _ := rfl
  right_inv _ := rfl

def separate : (Lane l labels k → PadKey.Block) ≃
    (Fin (KeyWords.size l t (wire labels k)) → PadKey.Block) × (Extra l labels k → PadKey.Block) :=
  (Equiv.piEquivPiSubtypeProd (fun a => a ∈ Set.range (cell l labels k))
    (fun _ => PadKey.Block)).trans
    (Equiv.prodCongr
      (Equiv.piCongrLeft (fun _ : Set.range (cell l labels k) => PadKey.Block)
        (Equiv.ofInjective (cell l labels k) (cell_injective l labels k))).symm
      (Equiv.refl _))

def join (T : Type) (i j : ℕ) : ((Fin i → T) × (Fin j → T)) ≃ (Fin (i+j) → T) where
  toFun p := Fin.append p.1 p.2
  invFun f := (fun x => f (Fin.castAdd j x),fun y => f (Fin.natAdd i y))
  left_inv p := Prod.ext (funext (Fin.append_left p.1 p.2)) (funext (Fin.append_right p.1 p.2))
  right_inv _ := Fin.append_castAdd_natAdd

def blocks : JointSpace.Y (owner l labels) X B (idx k) ≃ (Fin (count l labels k) → PadKey.Block) :=
  (coordinate l labels X B k).trans ((separate l labels k).trans
    ((Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr
      (Fintype.equivFin (Extra l labels k)) (Equiv.refl _))).trans (join _ _ _)))

theorem front (u : JointSpace.Y (owner l labels) X B (idx k))
    (i : Fin (KeyWords.size l t (wire labels k))) :
    blocks l labels X B k u (Fin.castAdd (extra l labels k) i) = readAt l labels k u i :=
  Fin.append_left (readAt l labels k u)
    (fun j => u.1 ((Fintype.equivFin (Extra l labels k)).symm j).val) i

theorem back (u : JointSpace.Y (owner l labels) X B (idx k))
    (j : Fin (extra l labels k)) :
    blocks l labels X B k u (Fin.natAdd (KeyWords.size l t (wire labels k)) j) =
      u.1 ((Fintype.equivFin (Extra l labels k)).symm j).val :=
  Fin.append_right (readAt l labels k u)
    (fun b => u.1 ((Fintype.equivFin (Extra l labels k)).symm b).val) j

def words (e : PadKey.Block ≃ (Fin m → W)) :
    JointSpace.Y (owner l labels) X B (idx k) ≃ (Fin (count l labels k * m) → W) :=
  (blocks l labels X B k).trans (LimbRate.flatten _ e)

theorem lookup (e : PadKey.Block ≃ (Fin m → W)) (u : JointSpace.Y (owner l labels) X B (idx k))
    (i : Fin (KeyWords.size l t (wire labels k))) (j : Fin m) :
    words l labels X B k e u (finProdFinEquiv (Fin.castAdd (extra l labels k) i,j)) =
      e (readAt l labels k u i) j :=
  (LimbRate.in_order e (blocks l labels X B k u) (Fin.castAdd (extra l labels k) i) j).trans
    (congrArg (fun b => e b j) (front l labels X B k u i))

end CST2.FlowLanes
#print axioms CST2.FlowLanes.own
#print axioms CST2.FlowLanes.extra_zero
#print axioms CST2.FlowLanes.exact_count
#print axioms CST2.FlowLanes.front
#print axioms CST2.FlowLanes.back
#print axioms CST2.FlowLanes.lookup
