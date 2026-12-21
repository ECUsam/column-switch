import GateAssemble
import GateTape
import PermCells
import PermPath

/-! Count concrete first-use keys on the final permutation graph.
No separate N ≤ P premise and no bound on the number of sessions. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.IssuedKeys
open FreshOrder GatePath PermPath PermLog FramedKey
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200

variable {J P H : Type} [DecidableEq J] {Y : J → Type} {t : ℕ}
  (M : Machine Y H) (s : H) (D : Codec P Y)
  (l : Label) (wire : J → List FramedKey.Byte)
  (x : ∀ j, Y j) (G : Graph) (addr : Fin t → Key)

/-- Every fresh stream slot identifies its actual prefix and one
assigned squeeze block. No requirement on work inputs or repeats. -/
def Seen : Prop :=
  ∀ i ∈ (GateTiming.run M s D t x).keys,
    (∀ k, fresh M s x i.val k → wire k = encode l (addr i)) ∧
    ∃ j z, Trace xorRate G z (PadKey.reversePath l (addr i,j))

theorem active (i : Fin t) (h : i ∈ (GateTiming.run M s D t x).keys) :
    ∃ k, fresh M s x i.val k := by
  by_contra he
  have hs : GateReceipt.stream (slot M s x D i.val) := (mem_filter.mp h).2
  rw [slot,dite_eq_right he] at hs
  exact hs

theorem inj (hw : Function.Injective wire) (hs : Seen M s D l wire x G addr) :
    Set.InjOn addr ↑(GateTiming.run M s D t x).keys := by
  intro i hi j hj he
  obtain ⟨a,ha⟩ := active M s D x i hi
  obtain ⟨b,hb⟩ := active M s D x j hj
  have e : a = b := hw (by rw [(hs i hi).1 _ ha,(hs j hj).1 _ hb,he])
  subst b
  exact Fin.ext (GatePath.unique M s x ha hb)

theorem count (hw : Function.Injective wire) (hs : Seen M s D l wire x G addr)
    (past : PermSteps.Later xorRate ∅ G) :
    (GateTiming.run M s D t x).keys.card ≤ G.card := by
  let ks := (GateTiming.run M s D t x).keys
  have he : ∀ k ∈ ks.image addr, ∃ j z, Trace xorRate G z (PadKey.reversePath l (k,j)) := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    exact (hs i hi).2
  have h := (online_bound l past _ he).2.2.2
  rw [card_image_of_injOn (inj M s D l wire x G addr hw hs)] at h
  exact h

theorem typed {R : Type} [DecidableEq (GateCodec.Input P R)]
    {W : GateCodec.Input P R → Type} (m : Machine W H) (s₀ : H)
    (c : Codec P W) (labels : GateTape.Labels P R)
    (y : ∀ j, W j) (hs : Seen m s₀ c l (GateTape.message l labels) y G addr)
    (past : PermSteps.Later xorRate ∅ G) :
    (GateTiming.run m s₀ c t y).keys.card ≤ G.card :=
  count m s₀ c l _ y G addr (GateTape.message_inj l labels) hs past

end CST2.IssuedKeys
#print axioms CST2.IssuedKeys.active
#print axioms CST2.IssuedKeys.inj
#print axioms CST2.IssuedKeys.count
#print axioms CST2.IssuedKeys.typed
