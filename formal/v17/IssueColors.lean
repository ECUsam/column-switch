import Mathlib.Data.List.Nodup

/-! The setup occupies color 22. Its three gated reads each issue a
gate and a work query before their own post. -/
namespace CST2.IssueColors
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
universe u v

def spread (i : Fin 22) : List ℕ :=
  if i.val = 3 then [23,26,3] else
  if i.val = 8 then [24,27,8] else
  if i.val = 12 then [25,28,12] else [i.val]

theorem nodup : (22 :: (List.finRange 22).flatMap spread).Nodup := by
  decide +kernel

theorem length : (22 :: (List.finRange 22).flatMap spread).length = 29 := by
  decide +kernel

theorem erase {I : Type u} {J : Type v} (f : I → J) {xs : List I}
    (h : (xs.map f).Nodup) : xs.Nodup :=
  List.Nodup.of_map f h
end CST2.IssueColors
#print axioms CST2.IssueColors.nodup
#print axioms CST2.IssueColors.length
#print axioms CST2.IssueColors.erase
