import AuditLog
import ReadGraphFrames

/-! A forward-only frame within the actual instrumented program.
The audit graph may initially differ from the oracle's partial graph.
Whenever they start equal they remain equal at the continuation,
including after replayed edges. Output postprocessing is arbitrary. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.FlowFrame
open PermLog PermPath FramedKey PadKey RawTrace PermProgram ReadGraphFrames
set_option maxHeartbeats 3300000
set_option maxRecDepth 9000

variable {Ω W U : Type} {t : ℕ} {s : Finset Ω} {w : Ω} {out : Ω → W}

/-- One paid forward instruction, or an old answer. The set formula
describes both cases without selecting an equality test for the edge. -/
theorem raw {R D : Type} [Fintype R] [Fintype D] [Zero R] [Zero D]
    {mix : R → R ≃ R} {G : Log R D} {logs : Ω → Log R D}
    {x : R × D} {cut : W} {next : R × D → Program (R × D) W}
    (h : Run mix t out logs G (.ask x cut next) s) (hw : w ∈ s)
    (can : G.card < t) :
    ∃ (y : R × D) (H : Log R D) (u : Finset Ω),
      G ⊆ H ∧ H.card ≤ G.card+1 ∧ (x,y) ∈ H ∧
      (∀ a, a ∈ H ↔ a = (x,y) ∨ a ∈ G) ∧ w ∈ u ∧
      Run mix t out logs H (next y) u := by
  cases h with
  | replay old more =>
    refine ⟨_,_,_,Subset.rfl,Nat.le_succ _,old,?_,hw,more⟩
    intro a
    exact ⟨Or.inr,fun ha => ha.elim (fun e => e.symm ▸ old) id⟩
  | capped _ full _ => exact (not_lt.mpr full can).elim
  | ask _ _ _ _ _ _ ans _ branches =>
    exact ⟨ans w,_,_,subset_insert ..,card_insert_le ..,mem_insert_self ..,
      fun _ => mem_insert,PermCells.chosen hw ans,branches (ans w) (PermCells.occupied hw ans)⟩

variable {G J : Graph} {logs : Ω → Graph} {f : Graph × U → W} {cut : U}

theorem one {x : Point} {next : Point → Query U}
    (h : Run xorRate t out logs G (JointReturn.map f (AuditLog.track J (.ask x cut next))) s)
    (hw : w ∈ s) (can : G.card < t) :
    ∃ (y : Point) (H : Graph) (u : Finset Ω) (J' : Graph),
      G ⊆ H ∧ H.card ≤ G.card+1 ∧ (x,y) ∈ H ∧ (J = G → J' = H) ∧ w ∈ u ∧
      Run xorRate t out logs H (JointReturn.map f (AuditLog.track J' (next y))) u := by
  rw [AuditLog.track,JointReturn.map] at h
  obtain ⟨y,H,u,sub,cap,edge,onSet,hu,hr⟩ := raw h hw can
  refine ⟨y,H,u,insert (x,y) J,sub,cap,edge,?_,hu,hr⟩
  intro eq
  ext a
  rw [mem_insert,eq,onSet]

theorem absorbed (p : List Block) {next : Point → Query U}
    (h : Run xorRate t out logs G
      (JointReturn.map f (AuditLog.track J (absorb p cut next))) s)
    (hw : w ∈ s) (can : G.card + p.length ≤ t) :
    ∃ (z : Point) (H : Graph) (u : Finset Ω) (J' : Graph),
      G ⊆ H ∧ H.card ≤ G.card + p.length ∧ Trace xorRate H z p ∧
      (J = G → J' = H) ∧ w ∈ u ∧
      Run xorRate t out logs H (JointReturn.map f (AuditLog.track J' (next z))) u := by
  induction p generalizing s next with
  | nil =>
    rw [absorb] at h
    exact ⟨_,_,_,_,Subset.rfl,le_rfl,.start,id,hw,h⟩
  | cons b p ih =>
    rw [absorb] at h
    rw [List.length_cons] at can ⊢
    obtain ⟨z,H,u,A,sub,cap,tr,sync,hu,nextRun⟩ := ih h hw (by omega)
    obtain ⟨y,L,v,B,sub',cap',edge,sync',hv,nextRun'⟩ := one nextRun hu (by omega)
    exact ⟨y,L,v,B,sub.trans sub',by omega,Trace.step (mono xorRate sub' tr) edge,
      fun e => sync' (sync e),hv,nextRun'⟩

theorem squeezed (l : Label) (k : Key) (j n : ℕ) {z : Point}
    {next : (Fin (n+1) → Block) → Query U}
    (tr : Trace xorRate G z (reversePath l (k,j)))
    (h : Run xorRate t out logs G
      (JointReturn.map f (AuditLog.track J (squeeze n z cut next))) s)
    (hw : w ∈ s) (can : G.card + n ≤ t) :
    ∃ (v : Fin (n+1) → Block) (H : Graph) (u : Finset Ω) (J' : Graph),
      G ⊆ H ∧ H.card ≤ G.card+n ∧ Produced l k j H v ∧
      (J = G → J' = H) ∧ w ∈ u ∧
      Run xorRate t out logs H (JointReturn.map f (AuditLog.track J' (next v))) u := by
  induction n generalizing j G J s z with
  | zero =>
    rw [squeeze] at h
    refine ⟨_,_,_,_,Subset.rfl,le_rfl,?_,id,hw,h⟩
    intro i
    have he : i = 0 := by omega
    subst i
    exact ⟨z,tr,rfl⟩
  | succ n ih =>
    rw [squeeze] at h
    obtain ⟨y,H,u,A,sub,cap,edge,sync,hu,hnext⟩ := one h hw (by omega)
    have nt : Trace xorRate H y (reversePath l (k,j+1)) := by
      change Trace xorRate H y (List.replicate (j+1) (0 : Block) ++ padded l k)
      rw [List.replicate_succ,List.cons_append]
      exact Trace.step (mono xorRate sub tr) edge
    obtain ⟨v,L,r,B,sub',cap',prod,sync',hr,hrest⟩ := ih (j+1) nt hnext hu (by omega)
    have ss := sub.trans sub'
    refine ⟨prepend z.1 v,L,r,B,ss,by omega,?_,fun e => sync' (sync e),hr,hrest⟩
    intro i
    cases i using Fin.cases with
    | zero => exact ⟨z,mono xorRate ss tr,rfl⟩
    | succ i =>
      obtain ⟨a,ta,ha⟩ := prod i
      rw [show j+1+i.val = j+i.succ.val by change j+1+i.val = j+(i.val+1); omega] at ta
      exact ⟨a,ta,ha⟩

variable (l : Label) (k : Key) (n : ℕ)
  {next : (Fin (n+1) → Block) → Query U}

theorem tracked
    (h : Run xorRate t out logs G
      (JointReturn.map f (AuditLog.track J (request l k n cut next))) s)
    (hw : w ∈ s) (can : G.card + (padded l k).length + n ≤ t) :
    ∃ (v : Fin (n+1) → Block) (H : Graph) (u : Finset Ω) (J' : Graph),
      G ⊆ H ∧ H.card ≤ G.card+(padded l k).length+n ∧ Produced l k 0 H v ∧
      (J = G → J' = H) ∧ w ∈ u ∧
      Run xorRate t out logs H (JointReturn.map f (AuditLog.track J' (next v))) u := by
  obtain ⟨z,H,u,A,sub,cap,tr,sync,hu,hnext⟩ :=
    absorbed (padded l k) (next:=fun z => squeeze n z cut next) h hw (by omega)
  obtain ⟨v,L,r,B,sub',cap',prod,sync',hr,hrest⟩ := squeezed l k 0 n tr hnext hu (by omega)
  exact ⟨v,L,r,B,sub.trans sub',by omega,prod,fun e => sync' (sync e),hr,hrest⟩

theorem blocks
    (h : Run xorRate t out logs G
      (JointReturn.map f (AuditLog.track J (request l k n cut next))) s)
    (hw : w ∈ s) (can : G.card + (padded l k).length + n ≤ t) :
    ∃ (v : Fin (n+1) → Block) (H : Graph) (u : Finset Ω) (J' : Graph),
      G ⊆ H ∧ H.card ≤ G.card+(padded l k).length+n ∧ Produced l k 0 H v ∧
      w ∈ u ∧ Run xorRate t out logs H (JointReturn.map f (AuditLog.track J' (next v))) u := by
  obtain ⟨v,H,u,A,sub,cap,prod,_,hu,r⟩ := tracked l k n h hw can
  exact ⟨v,H,u,A,sub,cap,prod,hu,r⟩

theorem synchronized
    (h : Run xorRate t out logs G
      (JointReturn.map f (AuditLog.track G (request l k n cut next))) s)
    (hw : w ∈ s) (can : G.card + (padded l k).length + n ≤ t) :
    ∃ (v : Fin (n+1) → Block) (H : Graph) (u : Finset Ω),
      G ⊆ H ∧ H.card ≤ G.card+(padded l k).length+n ∧ Produced l k 0 H v ∧
      w ∈ u ∧ Run xorRate t out logs H (JointReturn.map f (AuditLog.track H (next v))) u := by
  obtain ⟨v,H,u,A,sub,cap,prod,sync,hu,r⟩ := tracked l k n h hw can
  exact ⟨v,H,u,sub,cap,prod,hu,sync rfl ▸ r⟩

end CST2.FlowFrame
#print axioms CST2.FlowFrame.raw
#print axioms CST2.FlowFrame.one
#print axioms CST2.FlowFrame.absorbed
#print axioms CST2.FlowFrame.squeezed
#print axioms CST2.FlowFrame.tracked
#print axioms CST2.FlowFrame.blocks
#print axioms CST2.FlowFrame.synchronized
