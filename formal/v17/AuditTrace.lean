import AuditLog

/-! A recorder invariant for finite oracle programs, including both
cutoffs and hits in either direction. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.AuditTrace
open PermProgram PermLog OnlineCells
set_option maxHeartbeats 2900000
set_option maxRecDepth 8100
variable {A U W : Type} [DecidableEq A]
def records (r : W → Finset (A × A)) (G : Finset (A × A)) : Program A W → Prop
  | .done w => r w = G
  | @Program.coin _ _ _ _ _ next => ∀ a, records r G (next a)
  | .ask x cut next => r cut = G ∧ ∀ y, records r (insert (x,y) G) (next y)
  | .invert y cut next => r cut = G ∧ ∀ x, records r (insert (x,y) G) (next x)

theorem logged (r : W → Finset (A × A)) (f : Finset (A × A) × U → W)
    (hf : ∀ z, r (f z) = z.1) (G : Finset (A × A)) (c : Program A U) :
    records r G (JointReturn.map f (AuditLog.track G c)) := by
  induction c generalizing G with
  | done u => rw [AuditLog.track,JointReturn.map,records,hf]
  | coin k next ih =>
    rw [AuditLog.track,JointReturn.map,records]
    exact fun i => ih i _
  | ask x cut next ih =>
    rw [AuditLog.track,JointReturn.map,records]
    exact ⟨hf _,fun i => ih i _⟩
  | invert y cut next ih =>
    rw [AuditLog.track,JointReturn.map,records]
    exact ⟨hf _,fun i => ih i _⟩

variable {Ω R D : Type} [Fintype R] [Fintype D] [Zero R] [Zero D]
  {t : ℕ} {mix : R → R ≃ R} {G : Log R D} {s : Finset Ω}
  {out : Ω → W} {logs : Ω → Log R D} {c : Program (R × D) W}

theorem atChild {Z : Type} (ans : Ω → Z) {w : Ω} (hw : w ∈ s) :
    w ∈ child s ans (ans w) := mem_filter.mpr ⟨hw,rfl⟩

theorem exactLog (r : W → Log R D) (h : RawTrace.Run mix t out logs G c s)
    (hist : records r G c) (w : Ω) (hw : w ∈ s) : r (out w) = logs w := by
  induction h with
  | done emit =>
    rw [records] at hist
    rw [(emit _ hw).1,(emit _ hw).2,hist]
  | coin ans law branch ih =>
    rw [records] at hist
    have hm := atChild ans hw
    exact ih (ans w) ⟨w,hm⟩ (hist _) hm
  | @replay g s x y cut next e more ih =>
    rw [records] at hist
    exact ih (by simpa only [insert_eq_of_mem e] using hist.2 y) hw
  | @reverse g s x y cut next e more ih =>
    rw [records] at hist
    exact ih (by simpa only [insert_eq_of_mem e] using hist.2 x) hw
  | capped fresh full emit =>
    rw [records] at hist
    rw [(emit _ hw).1,(emit _ hw).2,hist.1]
  | limited fresh full emit =>
    rw [records] at hist
    rw [(emit _ hw).1,(emit _ hw).2,hist.1]
  | ask hr hd hp ht hg hx ans law branch ih =>
    rw [records] at hist
    have hm := atChild ans hw
    exact ih (ans w) ⟨w,hm⟩ (hist.2 _) hm
  | invert hr hd hp ht hg hy ans law branch ih =>
    rw [records] at hist
    have hm := atChild ans hw
    exact ih (ans w) ⟨w,hm⟩ (hist.2 _) hm

end CST2.AuditTrace
#print axioms CST2.AuditTrace.logged
#print axioms CST2.AuditTrace.exactLog
#print axioms CST2.AuditTrace.atChild
