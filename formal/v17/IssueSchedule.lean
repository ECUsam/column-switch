import IssueBank
import IssueShade

/-! The initial setup read followed by exactly 22 protocol draws and
three challenge/work pairs. All frame addresses and cursor positions
are computed from the slot index. -/
open scoped Classical
noncomputable section
namespace CST2.IssueSchedule
open IssueRoute IssueBank
open FramedKey JointCodec FlowOwner GateReceipt IssueCall TensorProfile
open IssueClaim WorkNumbers
set_option maxHeartbeats 3900000
set_option maxRecDepth 19200

variable {t p : ℕ} {l : Label} {names : Names t} {u : Family}
    {q : Routes} {zs : List Test}
    (fit : ∀ a, (PadKey.padded l (names.gate a)).length ≤ t)
    (tab : Table l names u p q zs)
    (sep : Function.Injective (taskOf q))
    (pass : ∀ j, (low (q j).digest).val < (IssueProtocol.rate u p j).2)

abbrev Call (l : Label) (names : Names t) (u : Family) (p : ℕ) :=
  Line l names (IssueProtocol.stage u p)

def calls (init : Call l names u p) : List (Call l names u p) :=
  init :: (IssueBank.list tab).flatMap (IssueGate.expand fit)

include sep in
theorem colors (is : List Row) :
    ((((is.map (atRow tab)).flatMap (IssueGate.expand fit)).map IssueCall.key).map (color q)) =
      is.flatMap IssueColors.spread := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons,List.flatMap_cons,List.map_append]
    rw [IssueShade.spread q fit _ i (row tab i) sep,ih]

include pass in
theorem live : ∀ v ∈ IssueBank.list tab, IssueGate.Valid v := by
  intro v hv
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
  exact IssueShade.valid q _ i (row tab i) pass

variable (init : Call l names u p) (addr : IssueCall.key init = idx setup)

include sep addr in
theorem identity :
    ((calls fit tab init).map IssueCall.key).map (color q) =
    22 :: (List.finRange 22).flatMap IssueColors.spread := by
  rw [calls,List.map_cons,List.map_cons,addr,IssueBank.list,colors fit tab sep]
  rfl

include sep addr in
theorem unique : ((calls fit tab init).map IssueCall.key).Nodup :=
  IssueColors.erase (color q) (by rw [identity fit tab sep init addr]; exact IssueColors.nodup)

include sep addr in
theorem count : (calls fit tab init).length = 29 := by
  have h := congrArg List.length (identity fit tab sep init addr)
  simpa only [List.length_map,IssueColors.length] using h

end CST2.IssueSchedule
#print axioms CST2.IssueSchedule.colors
#print axioms CST2.IssueSchedule.live
#print axioms CST2.IssueSchedule.identity
#print axioms CST2.IssueSchedule.unique
#print axioms CST2.IssueSchedule.count
