import StreamAssign

/-! An explicit finite address space large enough for every nonempty
path of every run, without fixing a list of expected invocations. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.StreamBound
open OnlineLoss OnlineCells PermCells PermLog PermOnline
set_option maxHeartbeats 2500000
set_option maxRecDepth 5300

variable {R D W Ω : Type} [Fintype R]

def paths (R : Type) [Fintype R] : ℕ → Finset (List R)
  | 0 => ∅
  | n+1 => (univ ×ˢ insert [] (paths R n)).image fun p => p.1 :: p.2

theorem contains {p : List R} {n : ℕ} : p ∈ paths R n ↔ p ≠ [] ∧ p.length ≤ n := by
  induction n generalizing p with
  | zero => cases p <;> simp [paths]
  | succ n ih =>
    cases p with
    | nil => simp [paths]
    | cons a p =>
      simp only [paths,mem_image,Prod.exists,mem_product,mem_univ,true_and,mem_insert,
        List.cons.injEq,List.cons_ne_nil,ne_eq,not_false_eq_true,List.length_cons,
        Nat.succ_le_succ_iff]
      constructor
      · rintro ⟨x,q,h,rfl,rfl⟩
        rcases h with rfl|h
        · simp
        · exact (ih.mp h).2
      · intro h
        refine ⟨a,p,?_,rfl,rfl⟩
        by_cases e : p = []
        · exact .inl e
        · exact .inr (ih.mpr ⟨e,h⟩)

variable [Fintype D] [Zero R] [Zero D] {mix : R → R ≃ R} {G : Log R D}

def Bounded (mix : R → R ≃ R) (G : Log R D) :=
  ∀ z p, Trace mix G z p → p.length ≤ G.card

omit [Fintype R] [Fintype D] in
theorem start : Bounded mix (∅ : Log R D) := by
  intro z p h
  cases h with
  | start => simp
  | step _ edge => simp at edge

omit [Fintype R] in
theorem extend (b : Bounded mix G) {x y : R × D} (fresh : (x,y) ∉ G)
    (safe : Reach mix G x.2 → y.2 ∉ F mix G) : Bounded mix (insert (x,y) G) := by
  intro z p h
  rw [card_insert_of_notMem fresh]
  rcases split_path mix safe h with old|⟨_,_,a,c,q,hq,_,rfl⟩
  · exact (b z p old).trans (Nat.le_succ _)
  · exact Nat.succ_le_succ (b _ _ hq)

variable {out : Ω → W} {P : Ω → ℕ} {logs : Ω → Log R D}
  {t q : ℕ} {d : Exec W t q} {s : Finset Ω} {w : Ω}

theorem limit (h : Nodes mix out P logs G d s) (b : Bounded mix G) (le : G.card ≤ t)
    (hw : w ∈ s) : Bounded mix (logs w) ∧ (logs w).card ≤ t := by
  induction h with
  | stop ok => rw [(ok w hw).2.2]; exact ⟨b,le⟩
  | same ans _ _ ih => exact ih (ans w) (occupied hw ans) b le (chosen hw ans)
  | ask hr hd hp ht hg hx ans law _ ih =>
    have occ := occupied hw ans
    have safe := (forward_ok hr hd hp ht hg hx (positive law occ)).2.2
    exact ih (ans w) occ (extend b (fun h => hx (mem_image.mpr ⟨_,h,rfl⟩)) safe)
      ((card_insert_le ..).trans hp) (chosen hw ans)
  | invert hr hd hp ht hg hy ans law _ ih =>
    have occ := occupied hw ans
    have dead := (backward_ok hr hd hp ht hg hy (positive law occ)).2.2
    exact ih (ans w) occ (extend b (fun h => hy (mem_image.mpr ⟨_,h,rfl⟩))
      (fun r => (dead r).elim)) ((card_insert_le ..).trans hp) (chosen hw ans)

end CST2.StreamBound
#print axioms CST2.StreamBound.contains
#print axioms CST2.StreamBound.start
#print axioms CST2.StreamBound.extend
#print axioms CST2.StreamBound.limit
