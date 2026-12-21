import IssueRoute

/-! The row number selects the key. The actual opening selects the
alphabet, phase test and claimed value. Neither is left to the cursor. -/
open scoped Classical
noncomputable section
namespace CST2.IssueBank
open IssueRoute
open FramedKey JointCodec FlowOwner GateReceipt IssueCall TensorProfile
open IssueClaim WorkNumbers
set_option maxHeartbeats 3900000
set_option maxRecDepth 19200

variable {t p : ℕ} {l : Label} {names : Names t} {u : Family}
    {q : Routes} {zs : List Test}

structure Table (l : Label) (names : Names t) (u : Family) (p : ℕ)
    (q : Routes) (zs : List Test) where
  size : zs.length = 22
  wire : ∀ i : Row, Wire l names u p (route q i) (zs.get (Fin.cast size.symm i))

variable (tab : Table l names u p q zs)

def atRow (i : Row) := probe (route q i) _ (tab.wire i)
def list := (List.finRange 22).map (atRow tab)

theorem row (i : Row) : (atRow tab i).d.k = route q i := address _ _ _

theorem order : (list tab).map Probe.claim = zs := by
  simp only [list,List.map_map]
  apply List.ext_getElem
  · rw [List.length_map,List.length_finRange,tab.size]
  · intro i hi hj
    rw [List.getElem_map,List.getElem_finRange,Function.comp_apply,atRow,IssueRoute.claim]
    rfl

theorem distinct : ((list tab).map Probe.key).Nodup := by
  apply IssueColors.erase (color q)
  have eq : ((list tab).map Probe.key).map (color q) = (List.finRange 22).map Fin.val := by
    simp only [list,List.map_map]
    apply List.map_congr_left
    intro i _
    change color q (idx (atRow tab i).d.k) = i.val
    rw [row,shade]
  rw [eq]
  exact (List.nodup_finRange _).map Fin.val_injective

end CST2.IssueBank
#print axioms CST2.IssueBank.row
#print axioms CST2.IssueBank.order
#print axioms CST2.IssueBank.distinct
