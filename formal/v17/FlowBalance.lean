import FlowHistory
import FlowCodec
import FlowGrind

/-! A replay pays for every work request, even a repeated one, and
for the new edges of all framed reads. Every stream selected by the
adaptive controller has its first padded block in the final graph. -/
open scoped Classical
noncomputable section
namespace CST2.FlowBalance
open GateReceipt JointCodec FramedKey FlowOwner PermPath ConcreteTrace
open FlowCore FlowHistory
set_option maxHeartbeats 2500000
set_option maxRecDepth 11000

variable {P R X V U B : Type} {l : Label} {t : ℕ}
    {labels : GateTape.Labels P (Ordinary R t)} [Nonempty (K P R)] [DecidableEq (K P R)]
    {g : Driver l labels V U} {a : ℕ} {w : executions (Cell l labels X B)}
    {n : ℕ} {s : State V} {G L : Graph} {u : U}
    (D : GatePath.Codec P (Cell l labels X B))
    (hd : ∀ j, D.decode j = FlowCodec.decode j)

omit [DecidableEq (K P R)] in
include hd in
theorem balance (h : Replay g a w n s G u L) :
    L.card + FlowGrind.calls (machine g a X B) s D w n ≤ G.card + s.1 := by
  induction h with
  | zero => simp only [FlowGrind.calls,Nat.add_zero,Nat.le_add_right]
  | halt h => rw [FlowGrind.calls,stops g a X B _ h]; exact Nat.le_add_right _ _
  | @tree n s G u L i f h _ ih =>
    have idle : ¬ ∃ d v, D.decode (.inl (some i)) = .work d v := by
      rintro ⟨d,v,he⟩
      rw [hd] at he
      exact nomatch he
    rw [FlowGrind.calls]
    simp only [machine,h,position,ite_eq_right idle,Nat.zero_add,update]
    exact ih
  | @work n s G u L d j f h _ ih =>
    have pay : ∃ c v, D.decode (task d j) = .work c v := ⟨d,j,hd _⟩
    have can := cost g a s
    rw [h,FlowCore.price] at can
    rw [FlowGrind.calls]
    simp only [machine,h,position,ite_eq_left pay,update]
    change L.card + (1 + FlowGrind.calls (machine g a X B) (s.1-1, f (w (task d j)).2)
      D w n) ≤ G.card + s.1
    omega
  | @frame n s G u L k m fit f H h _ cap _ _ ih =>
    have idle : ¬ ∃ d v, D.decode (idx k) = .work d v := by
      rintro ⟨d,v,he⟩
      rw [hd] at he
      have ne := (FlowCodec.work_iff _ _ _).mp he
      exact nomatch ne
    have can := cost g a s
    rw [h,FlowCore.price] at can
    rw [FlowGrind.calls]
    simp only [machine,h,position,ite_eq_right idle,Nat.zero_add,update]
    exact ih.trans (by dsimp only; omega)

include hd in
theorem first (h : Replay g a w n s G u L) :
    ∀ j ∈ FreshOrder.keys (machine g a X B) w n s, GateReceipt.stream (D.decode j) →
      ∃ z, PermLog.Trace xorRate L z
        (PadKey.reversePath l (JointWire.key labels (serial P R t j),0)) := by
  induction h with
  | zero => simp only [FreshOrder.keys,Finset.notMem_empty,IsEmpty.forall_iff,implies_true]
  | halt h =>
    rw [FreshOrder.keys,stops g a X B _ h]
    exact fun j hj => False.elim (Finset.notMem_empty j hj)
  | tree h _ ih =>
    rw [FreshOrder.keys]
    simp only [machine,h,position,update,Finset.mem_insert]
    rintro j (rfl | hj) hs
    · rw [hd] at hs
      exact False.elim hs
    · exact ih j hj hs
  | work h _ ih =>
    rw [FreshOrder.keys]
    simp only [machine,h,position,update,Finset.mem_insert]
    rintro j (rfl | hj) hs
    · rw [hd] at hs
      exact False.elim hs
    · exact ih j hj hs
  | frame h _ _ rates more ih =>
    rw [FreshOrder.keys]
    simp only [machine,h,position,update,Finset.mem_insert]
    rintro j (rfl | hj) hs
    · obtain ⟨z,hz,_⟩ := rates 0
      exact ⟨z,PermLog.mono xorRate (later more) hz⟩
    · exact ih j hj hs

include hd in
theorem hit (h : Replay g a w n s G u L) :
    ∀ j ∈ FreshOrder.keys (machine g a X B) w n s, GateReceipt.stream (D.decode j) →
      ∃ i z, PermLog.Trace xorRate L z
        (PadKey.reversePath l (JointWire.key labels (serial P R t j),i)) :=
  fun j hj hs => ⟨0,first D hd h j hj hs⟩

end CST2.FlowBalance
#print axioms CST2.FlowBalance.balance
#print axioms CST2.FlowBalance.first
#print axioms CST2.FlowBalance.hit
