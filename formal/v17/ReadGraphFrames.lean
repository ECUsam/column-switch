import ReadGraph

/-! A real finite forward-calling program for an absorb and squeeze.
Paths are reversed, so the recursive call on the tail executes first.
The first squeeze block is the final absorption output. Each additional
rate block asks once with zero input. Hits and fresh draws may interleave. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.ReadGraphFrames
open PermLog PermPath FramedKey PadKey RawTrace PermProgram
set_option maxHeartbeats 3000000
set_option maxRecDepth 9100

abbrev Point := ReadGraphPath.Point
abbrev Query (W : Type) := Program Point W

variable {W Ω : Type}

def input (z : Point) (b : Block) : Point := (xorRate z.1 b,z.2)

def absorb : List Block → W → (Point → Query W) → Query W
  | [],_,next => next (0,0)
  | b :: p,cut,next => absorb p cut (fun z => .ask (input z b) cut next)

def prepend {n : ℕ} (b : Block) (v : Fin n → Block) : Fin (n+1) → Block :=
  Fin.cases b v

def squeeze : (n : ℕ) → Point → W → ((Fin (n+1) → Block) → Query W) → Query W
  | 0,z,_,next => next (fun _ => z.1)
  | n+1,z,cut,next => .ask (input z 0) cut
      (fun y => squeeze n y cut (fun v => next (prepend z.1 v)))

def request (l : Label) (k : Key) (n : ℕ) (cut : W)
    (next : (Fin (n+1) → Block) → Query W) : Query W :=
  absorb (padded l k) cut (fun z => squeeze n z cut next)

variable {G : Graph} {t : ℕ} {out : Ω → W} {logs : Ω → Graph}
    {s : Finset Ω} {w : Ω} {cut : W}

/-- Either fresh budget remains, or this particular execution is known
not to have emitted the cutoff value. Replays require no fresh budget. -/
theorem ask {R D : Type} [Fintype R] [Fintype D] [Zero R] [Zero D]
    {mix : R → R ≃ R} {G : Log R D} {logs : Ω → Log R D}
    {x : R × D} {next : R × D → Program (R × D) W}
    (h : Run mix t out logs G (.ask x cut next) s) (hw : w ∈ s)
    (can : G.card < t ∨ out w ≠ cut) :
    ∃ (y : R × D) (H : Log R D) (u : Finset Ω), G ⊆ H ∧ H.card ≤ G.card+1 ∧ (x,y) ∈ H ∧ w ∈ u ∧
      Run mix t out logs H (next y) u := by
  cases h with
  | replay old more => exact ⟨_,_,_,Subset.rfl,Nat.le_succ _,old,hw,more⟩
  | capped _ full emit =>
    exact (can.elim (fun lt => (not_lt.mpr full) lt) (fun ne => ne (emit w hw).1)).elim
  | ask _ _ _ _ _ _ ans _ branches =>
    exact ⟨ans w,_,_,subset_insert ..,card_insert_le ..,mem_insert_self ..,
      PermCells.chosen hw ans,branches (ans w) (PermCells.occupied hw ans)⟩

theorem absorbed (p : List Block) {next : Point → Query W}
    (h : Run xorRate t out logs G (absorb p cut next) s) (hw : w ∈ s)
    (can : G.card + p.length ≤ t ∨ out w ≠ cut) :
    ∃ (z : Point) (H : Graph) (u : Finset Ω), G ⊆ H ∧ H.card ≤ G.card + p.length ∧ Trace xorRate H z p ∧
      w ∈ u ∧ Run xorRate t out logs H (next z) u := by
  induction p generalizing s next with
  | nil =>
    rw [absorb] at h
    exact ⟨_,_,_,Subset.rfl,le_rfl,.start,hw,h⟩
  | cons b p ih =>
    rw [absorb] at h
    rw [List.length_cons] at can ⊢
    obtain ⟨z,H,u,sub,cap,tr,hu,nextRun⟩ :=
      ih h hw (can.imp_left (fun _ => by omega))
    obtain ⟨y,J,v,sub',cap',edge,hv,nextRun'⟩ :=
      ask nextRun hu (can.imp_left (fun _ => by omega))
    exact ⟨y,J,v,sub.trans sub',by omega,Trace.step (mono xorRate sub' tr) edge,hv,nextRun'⟩

def Produced (l : Label) (k : Key) (j : ℕ) (G : Graph) {n : ℕ}
    (v : Fin n → Block) :=
  ∀ i : Fin n, ∃ z, Trace xorRate G z (reversePath l (k,j+i.val)) ∧ z.1 = v i

theorem squeezed (l : Label) (k : Key) (j n : ℕ) {z : Point}
    {next : (Fin (n+1) → Block) → Query W}
    (tr : Trace xorRate G z (reversePath l (k,j)))
    (h : Run xorRate t out logs G (squeeze n z cut next) s) (hw : w ∈ s)
    (can : G.card + n ≤ t ∨ out w ≠ cut) :
    ∃ (v : Fin (n+1) → Block) (H : Graph) (u : Finset Ω), G ⊆ H ∧ H.card ≤ G.card+n ∧ Produced l k j H v ∧
      w ∈ u ∧ Run xorRate t out logs H (next v) u := by
  induction n generalizing j G s z with
  | zero =>
    rw [squeeze] at h
    refine ⟨_,_,_,Subset.rfl,le_rfl,?_,hw,h⟩
    intro i
    have he : i = 0 := by omega
    subst i
    exact ⟨z,tr,rfl⟩
  | succ n ih =>
    rw [squeeze] at h
    obtain ⟨y,H,u,sub,cap,edge,hu,hnext⟩ := ask h hw (can.imp_left (fun _ => by omega))
    have nt : Trace xorRate H y (reversePath l (k,j+1)) := by
      change Trace xorRate H y (List.replicate (j+1) (0 : Block) ++ padded l k)
      rw [List.replicate_succ,List.cons_append]
      exact Trace.step (mono xorRate sub tr) edge
    obtain ⟨v,J,r,sub',cap',prod,hr,hrest⟩ :=
      ih (j+1) nt hnext hu (can.imp_left (fun _ => by omega))
    have ss := sub.trans sub'
    refine ⟨prepend z.1 v,J,r,ss,by omega,?_,hr,hrest⟩
    intro i
    cases i using Fin.cases with
    | zero => exact ⟨z,mono xorRate ss tr,rfl⟩
    | succ i =>
      obtain ⟨a,ta,ha⟩ := prod i
      rw [show j+1+i.val = j+i.succ.val by change j+1+i.val = j+(i.val+1); omega] at ta
      exact ⟨a,ta,ha⟩

theorem blocks (l : Label) (k : Key) (n : ℕ)
    {next : (Fin (n+1) → Block) → Query W}
    (h : Run xorRate t out logs G (request l k n cut next) s) (hw : w ∈ s)
    (can : G.card + (padded l k).length + n ≤ t ∨ out w ≠ cut) :
    ∃ (v : Fin (n+1) → Block) (H : Graph) (u : Finset Ω), G ⊆ H ∧ H.card ≤ G.card+(padded l k).length+n ∧ Produced l k 0 H v ∧
      w ∈ u ∧ Run xorRate t out logs H (next v) u := by
  obtain ⟨z,H,u,sub,cap,tr,hu,hnext⟩ := absorbed (padded l k) (next:=fun z => squeeze n z cut next) h hw
    (can.imp_left (fun _ => by omega))
  obtain ⟨v,J,r,sub',cap',prod,hr,hrest⟩ := squeezed l k 0 n tr hnext hu
    (can.imp_left (fun _ => by omega))
  exact ⟨v,J,r,sub.trans sub',by omega,prod,hr,hrest⟩

end CST2.ReadGraphFrames
#print axioms CST2.ReadGraphFrames.ask
#print axioms CST2.ReadGraphFrames.absorbed
#print axioms CST2.ReadGraphFrames.squeezed
#print axioms CST2.ReadGraphFrames.blocks
