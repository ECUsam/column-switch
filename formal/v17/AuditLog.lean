import JointProgram

/-! Retain the exact graph of answered forward and inverse calls on
every return path. A cutoff observes the log before the unpaid answer. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.AuditLog
open PermProgram
variable {A U : Type} [DecidableEq A]

def track (G : Finset (A × A)) : Program A U → Program A (Finset (A × A) × U)
  | .done u => .done (G,u)
  | @Program.coin _ _ _ _ k next => .coin k (fun a => track G (next a))
  | .ask x cut next => .ask x (G,cut) (fun y => track (insert (x,y) G) (next y))
  | .invert y cut next => .invert y (G,cut) (fun x => track (insert (x,y) G) (next x))

theorem done (G : Finset (A × A)) (u : U) : track G (.done u) = .done (G,u) := by
  rw [track]

end CST2.AuditLog
#print axioms CST2.AuditLog.done
