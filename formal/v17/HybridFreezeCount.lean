import HybridFreeze
import HybridTargetsCost

/-! The local exclusions for CST3 are covered by one potential target
per earlier row, plus starts, level constraints or registrations. These
are targets at the instant of the fresh query. No global noncollision
condition on unrelated addresses is required. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.HybridFreezeCount
open HybridFreeze
set_option maxHeartbeats 800000

variable {S B D : Type} [DecidableEq D] [Fintype D] {m : ℕ}

def earlier (L : Log S B D m) (i : Fin m) : Finset D :=
  (univ.filter (fun j => j < i)).biUnion fun j => (prior L j (L.frame i)).toFinset

def extra (L : Log S B D m) (i : Fin m) : Finset D :=
  if link (L.frame i) then L.starts else
    match L.frame i with
    | .wrap s => TreeCount.known L.birth s i.val
    | _ => ∅

def targets (L : Log S B D m) (levels : Fin m → Finset D) (i : Fin m) : Finset D :=
  if L.frame i = .level then levels i else earlier L i ∪ extra L i

variable {L : Log S B D m} {levels : Fin m → Finset D}

omit [Fintype D] in
theorem earlier_cap (L : Log S B D m) (i : Fin m) :
    (earlier L i).card ≤ i.val := by
  let I := univ.filter (fun j : Fin m => j < i)
  have h : I.card ≤ i.val := by
    have maps : Set.MapsTo Fin.val (I : Set (Fin m)) (range i.val) := by
      intro j hj
      exact mem_range.mpr (mem_filter.mp hj).2
    simpa only [card_range] using card_le_card_of_injOn Fin.val maps Fin.val_injective.injOn
  unfold earlier
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _j ∈ I, 1 := by
      apply sum_le_sum
      intro j _
      cases prior L j (L.frame i) <;> simp
    _ ≤ i.val := by simpa using h

theorem cap {R : ℕ} (starts : L.starts.card ≤ 212990)
    (hl : ∀ i, L.frame i = .level → (levels i).card ≤ 212990)
    (regs : ∀ s, (TreeCount.known L.birth s m).card ≤ R) (i : Fin m) :
    (targets L levels i).card ≤ i.val + R + 212990 := by
  have aux : (extra L i).card ≤ R + 212990 := by
    unfold extra
    split
    · exact starts.trans (Nat.le_add_left ..)
    · cases hf : L.frame i with
      | wrap s =>
        refine le_trans (card_le_card ?_) ((regs s).trans (Nat.le_add_right ..))
        intro x hx
        exact mem_filter.mpr ⟨mem_univ _,le_trans (mem_filter.mp hx).2 i.isLt.le⟩
      | _ => simp
  rw [targets]
  split
  · exact (hl i ‹_›).trans (Nat.le_add_left ..)
  · rw [Nat.add_assoc]
    exact (card_union_le _ _).trans (Nat.add_le_add (earlier_cap L i) aux)

theorem level_hit {i : Fin m} (hi : L.frame i = .level)
    (hit : output L i ∈ levels i) : output L i ∈ targets L levels i := by
  rwa [targets,ite_eq_left hi]

theorem clean (h : ∀ i, output L i ∉ targets L levels i) : Clean L := by
  constructor
  · intro j i lt eq
    have ne : L.frame i ≠ .level := by
      intro hf
      simp [hf,prior,link,finalRow] at eq
    apply h i
    rw [targets,ite_eq_right ne]
    refine mem_union.mpr (.inl (mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,lt⟩,?_⟩))
    rw [eq]
    simp
  · intro i lk hs
    have ne : L.frame i ≠ .level := by
      intro hf
      simp [hf,link] at lk
    apply h i
    rw [targets,ite_eq_right ne]
    refine mem_union.mpr (.inr ?_)
    rwa [extra,ite_eq_left lk]
  · intro i s f hr
    apply h i
    simp [targets,extra,f,link,TreeCount.known,hr]

end CST2.HybridFreezeCount
