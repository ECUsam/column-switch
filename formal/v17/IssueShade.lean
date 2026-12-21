import IssueRoute

/-! Compute every physical query position. Distinct work inputs
allow the replay to use the fresh-key cursor lemma. -/
open scoped Classical
noncomputable section
namespace CST2.IssueShade
open IssueRoute
open FramedKey JointCodec FlowOwner GateReceipt IssueCall TensorProfile
open IssueClaim WorkNumbers
set_option maxHeartbeats 3900000
set_option maxRecDepth 19200

variable {t p : ℕ} {l : Label} {names : Names t} {u : Family}
    (q : Routes) (fit : ∀ a, (PadKey.padded l (names.gate a)).length ≤ t)
    (v : Read l names u p)

theorem post (i : Gates) (addr : v.d.k = postKey q i)
    (sep : Function.Injective (taskOf q)) :
    ((IssueGate.expand fit v).map IssueCall.key).map (color q) =
      [23+i.val,26+i.val,batch i] := by
  have atKey : v.key = idx (t:=t) (postKey q i) := congrArg _ addr
  rw [IssueGate.expand,addr,postKey]
  change [23+i.val,workId q (taskOf q i),color q v.key] = _
  rw [task_id sep,atKey]
  rfl

theorem spread (i : Row) (addr : v.d.k = route q i)
    (sep : Function.Injective (taskOf q)) :
    ((IssueGate.expand fit v).map IssueCall.key).map (color q) =
      IssueColors.spread i := by
  unfold route at addr
  unfold IssueColors.spread
  split at addr
  · rename_i h
    rw [ite_eq_left h]
    exact post q fit v 0 addr sep
  · rename_i h
    rw [ite_eq_right h]
    split at addr
    · rename_i e
      rw [ite_eq_left e]
      exact post q fit v 1 addr sep
    · rename_i e
      rw [ite_eq_right e]
      split at addr
      · rename_i z
        rw [ite_eq_left z]
        exact post q fit v 2 addr sep
      · rename_i z
        rw [ite_eq_right z,IssueGate.expand,addr,plain]
        change [color q v.key] = _
        rw [show v.key = idx (plain i) from congrArg _ addr]
        rfl

theorem valid (i : Row) (addr : v.d.k = route q i)
    (pass : ∀ j, (low (q j).digest).val < (IssueProtocol.rate u p j).2) :
    IssueGate.Valid v := by
  unfold route at addr
  split at addr
  · rw [IssueGate.Valid,addr]; exact pass 0
  · split at addr
    · rw [IssueGate.Valid,addr]; exact pass 1
    · split at addr
      · rw [IssueGate.Valid,addr]; exact pass 2
      · rw [IssueGate.Valid,addr]; trivial

end CST2.IssueShade
#print axioms CST2.IssueShade.post
#print axioms CST2.IssueShade.spread
#print axioms CST2.IssueShade.valid
