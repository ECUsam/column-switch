import LimbCutoff

/-! Incremental finite cursor for a partially defined word tape. The
stop test comes before the next lookup. Accepted and rejected words
both consume one position. No data after a successful prefix are used. -/
noncomputable section
namespace CST2.ReadGraphScan
open LimbSampling
set_option maxHeartbeats 2000000
set_option maxRecDepth 4800

variable {W X : Type} [Fintype W] {n k : ℕ}

def scan : (n : ℕ) → Program W X → (Fin n → Option W) → Option X
  | 0,p,_ => stop p
  | n+1,p,u => match stop p with
    | some x => some x
    | none => (u 0).bind fun w => scan n (advance p w) (fun j => u j.succ)

def Reads (u : Fin n → Option W) (hk : k ≤ n) (v : Fin k → W) :=
  ∀ i, u (Fin.castLE hk i) = some (v i)

theorem done (x : X) (u : Fin n → Option W) :
    scan n (.done x) u = some x := by cases n <;> rfl

theorem step {p : Program W X} {u : Fin (n+1) → Option W} {w : W}
    (pending : stop p = none) (head : u 0 = some w) :
    scan (n+1) p u = scan n (advance p w) (fun j => u j.succ) := by
  rw [scan,pending,head]
  rfl

omit [Fintype W] in
theorem push {u : Fin (n+1) → Option W} {w : W} {v : Fin k → W}
    {hk : k ≤ n} (head : u 0 = some w)
    (tail : Reads (fun j : Fin n => u j.succ) hk v) :
    Reads u (Nat.succ_le_succ hk) (Fin.cases w v) := by
  intro i
  cases i using Fin.cases with
  | zero => exact head
  | succ j => exact tail j

theorem sound (p : Program W X) (u : Fin n → Option W) (x : X)
    (h : scan n p u = some x) :
    ∃ k, ∃ hk : k ≤ n, ∃ v : Fin k → W, Reads u hk v ∧ run k p v = some x := by
  induction n generalizing p with
  | zero => exact ⟨0,le_rfl,Fin.elim0,fun i => Fin.elim0 i,h⟩
  | succ n ih =>
    cases hp : stop p with
    | some y =>
      have he : y = x := by simpa [scan,hp] using h
      exact ⟨0,Nat.zero_le _,Fin.elim0,fun i => Fin.elim0 i,
        hp.trans (congrArg some he)⟩
    | none =>
      cases hu : u 0 with
      | none => simp [scan,hp,hu] at h
      | some w =>
        rw [step hp hu] at h
        obtain ⟨k,hk,v,tail,r⟩ := ih _ _ h
        let tape : Fin (k+1) → W := Fin.cases w v
        refine ⟨k+1,Nat.succ_le_succ hk,tape,?_,?_⟩
        · exact push (u:=u) (w:=w) (v:=v) hu tail
        · rw [run]
          simpa only [tape,Fin.cases_zero,Fin.cases_succ] using r

theorem complete (p : Program W X) (u : Fin n → Option W) (x : X)
    (hk : k ≤ n) (v : Fin k → W) (read : Reads u hk v) (h : run k p v = some x) :
    scan n p u = some x := by
  induction k generalizing n p with
  | zero =>
    cases p with
    | done a => rw [done]; exact h
    | ask r next => contradiction
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases p with
      | done a =>
        rw [done]
        rw [LimbCutoff.finished] at h
        exact h
      | ask r next =>
        have h0 : u 0 = some (v 0) := read 0
        rw [step (p:=.ask r next) rfl h0]
        exact ih _ _ (Nat.le_of_succ_le_succ hk) (fun j => v j.succ)
          (fun j => read j.succ) h

theorem persist (p : Program W X) (u v : Fin n → Option W) (x : X)
    (sub : ∀ i w, u i = some w → v i = some w) (h : scan n p u = some x) :
    scan n p v = some x := by
  obtain ⟨k,hk,tape,read,r⟩ := sound _ _ _ h
  exact complete _ _ _ hk tape (fun i => sub _ _ (read i)) r

end CST2.ReadGraphScan
#print axioms CST2.ReadGraphScan.done
#print axioms CST2.ReadGraphScan.step
#print axioms CST2.ReadGraphScan.push
#print axioms CST2.ReadGraphScan.sound
#print axioms CST2.ReadGraphScan.complete
#print axioms CST2.ReadGraphScan.persist
