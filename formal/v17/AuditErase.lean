import AuditLog

/-! A graph recorded by the program is separate from the graph used by
the interpreter for repeats and stopping. Forgetting the former recovers
the original finite program syntactically, including both cutoffs. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.AuditErase
open PermProgram OnlineLoss PermPath ConcreteTrace TreeMachine JointSpace JointProgram CheckedLog
set_option maxHeartbeats 3600000
set_option maxRecDepth 9800

variable {A U V W : Type}

theorem compose (f : U → V) (g : V → W) (c : Program A U) :
    JointReturn.map g (JointReturn.map f c) = JointReturn.map (g ∘ f) c := by
  induction c with
  | done => simp only [JointReturn.map,Function.comp_apply]
  | coin k next ih => simp only [JointReturn.map,ih]
  | ask x cut next ih => simp only [JointReturn.map,ih,Function.comp_apply]
  | invert y cut next ih => simp only [JointReturn.map,ih,Function.comp_apply]

theorem erase [DecidableEq A] (G : Finset (A × A)) (c : Program A U) :
    JointReturn.map Prod.snd (AuditLog.track G c) = c := by
  induction c generalizing G with
  | done => rw [AuditLog.track,JointReturn.map]
  | coin k next ih => simp only [AuditLog.track,JointReturn.map,ih]
  | ask x cut next ih => simp only [AuditLog.track,JointReturn.map,ih]
  | invert y cut next ih => simp only [AuditLog.track,JointReturn.map,ih]

theorem post [DecidableEq A] (f : U → V) (G : Finset (A × A)) (c : Program A U) :
    JointReturn.map (f ∘ Prod.snd) (AuditLog.track G c) = JointReturn.map f c := by
  rw [← compose,erase]

theorem map_pay [DecidableEq A] (t : ℕ) (c : Program A U) (H : Finset (A × A))
    (π : Equiv.Perm A) (f : U → V) (g : V → ℚ) :
    PermProgram.pay t (JointReturn.map f c) H π g = PermProgram.pay t c H π (g ∘ f) := by
  unfold PermProgram.pay
  induction c generalizing H with
  | done => simp only [JointReturn.map,fixed,expect,Function.comp_apply]
  | coin k next ih =>
    rw [JointReturn.map,fixed,fixed,expect,expect]
    exact congrArg (OnlineLoss.weighted k) (funext fun a => ih a H)
  | ask x cut next ih =>
    rw [JointReturn.map,fixed,fixed]
    split
    · exact ih _ _
    split
    · exact ih _ _
    rfl
  | invert y cut next ih =>
    rw [JointReturn.map,fixed,fixed]
    split
    · exact ih _ _
    split
    · exact ih _ _
    rfl

theorem pay [DecidableEq A] (t : ℕ) (c : Program A U) (G H : Finset (A × A))
    (π : Equiv.Perm A) (f : U → ℚ) :
    PermProgram.pay t (AuditLog.track G c) H π (fun z => f z.2) =
      PermProgram.pay t c H π f := by
  exact (map_pay t (AuditLog.track G c) H π Prod.snd f).symm.trans
    (by rw [erase])

theorem map_probability [Fintype A] [DecidableEq A]
    (t : ℕ) (c : Program A U) (f : U → V) (bad : V → Prop) :
    PermProgram.probability t c (fun z => bad (f z)) =
      PermProgram.probability t (JointReturn.map f c) bad := by
  unfold PermProgram.probability
  apply congrArg (fun x : ℚ => x / Fintype.card (Equiv.Perm A))
  exact sum_congr rfl fun π _ => (map_pay t c ∅ π f (fun v => if bad v then 1 else 0)).symm

theorem probability [Fintype A] [DecidableEq A] (t : ℕ) (c : Program A U)
    (G : Finset (A × A)) (bad : U → Prop) :
    PermProgram.probability t (AuditLog.track G c) (fun z => bad z.2) =
      PermProgram.probability t c bad := by
  exact (map_probability t _ Prod.snd bad).trans (by rw [erase])

theorem map_mass {R D : Type} [Fintype R] [Fintype D]
    (t : ℕ) (c : Program (R × D) U) (f : U → V) (bad : V → Prop) :
    PermBridge.mass t c (fun z => bad (f z)) =
      PermBridge.mass t (JointReturn.map f c) bad :=
  map_probability t c f bad

variable {X H S B : Type} {t : ℕ}
    (plan : TreeProgram.Plan (Private X) H S B digest t)
    (c : Other (Private X) digest t → Query U)

/-- The tree entries and the number of entries are copied unchanged. -/
def dropGraph (z : End S B (Graph × U)) : End S B U :=
  ⟨z.context.2,z.count,z.entries⟩

theorem branch (w : Coins X t) :
    JointReturn.map dropGraph
      (JointProgram.branch plan (fun z => AuditLog.track ∅ (c z)) w) =
      JointProgram.branch plan c w := by
  unfold JointProgram.branch
  rw [compose]
  exact post (stamped plan w) ∅ (c w.1)

variable [Fintype X] [Nonempty X]

theorem program :
    JointReturn.map dropGraph (JointProgram.program plan (fun z => AuditLog.track ∅ (c z))) =
      JointProgram.program plan c := by
  unfold JointProgram.program
  rw [JointReturn.map]
  exact congrArg (Program.coin (flat (Coins X t))) (funext (branch plan c))

theorem joint (bad : End S B U → Prop) :
    PermBridge.mass t (JointProgram.program plan (fun z => AuditLog.track ∅ (c z)))
      (fun z => bad (dropGraph z)) = PermBridge.mass t (JointProgram.program plan c) bad :=
  (map_mass t _ dropGraph bad).trans (by rw [program])

section Reader
variable {I F K C : Type} [Field F] [Field K] [Algebra F K] [Fintype K] [Fintype C]
    {a b : ℕ} (R : Reader U I S B V F K C a b) (child : B → Bool → digest)

def liftReader : Reader (Graph × U) I S B V F K C a b where
  transcript z := R.transcript z.2
  complete z := R.complete z.2
  decode := R.decode
  requests z := R.requests z.2

theorem failed (z : End S B (Graph × U)) :
    CheckedLog.failed (liftReader R) child z = CheckedLog.failed R child (dropGraph z) := rfl

theorem joint_failed :
    PermBridge.mass t (JointProgram.program plan (fun z => AuditLog.track ∅ (c z)))
      (fun z => CheckedLog.failed (liftReader R) child z = true) =
    PermBridge.mass t (JointProgram.program plan c)
      (fun z => CheckedLog.failed R child z = true) :=
  joint plan c (fun z => CheckedLog.failed R child z = true)

end Reader

end CST2.AuditErase
#print axioms CST2.AuditErase.compose
#print axioms CST2.AuditErase.erase
#print axioms CST2.AuditErase.post
#print axioms CST2.AuditErase.map_pay
#print axioms CST2.AuditErase.pay
#print axioms CST2.AuditErase.map_probability
#print axioms CST2.AuditErase.probability
#print axioms CST2.AuditErase.map_mass
#print axioms CST2.AuditErase.branch
#print axioms CST2.AuditErase.program
#print axioms CST2.AuditErase.joint
#print axioms CST2.AuditErase.failed
#print axioms CST2.AuditErase.joint_failed
