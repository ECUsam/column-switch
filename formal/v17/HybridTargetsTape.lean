import HybridTargetsFrame
import HybridFreezeCost
import TreeMachine

/-!
Previsibility of CST3 targets from a causal transcript, D.3. The same
other coins and the same strict answer prefix determine whether the next
query exists, its frame, older raw input rows and the registrations so
far. Future length, future inputs and future registrations may differ.
-/
open Finset
open scoped Classical
noncomputable section
namespace CST2.HybridTargetsTape
open HybridFreeze HybridTargets HybridFreezeCount HybridTargetsFrame TreeMachine
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {S B : Type} {m n : ℕ}
  {L : Log S B State m} {L' : Log S B State n} {i : Fin m} {i' : Fin n}

structure Prefix (L : Log S B State m) (L' : Log S B State n) (i : Fin m) (i' : Fin n) : Prop where
  time : i.val = i'.val
  kind : L.frame i = L'.frame i'
  slot : L.slot = L'.slot
  top : L.top = L'.top
  old : ∀ (j : Fin m) (k : Fin n), j.val = k.val → j < i →
    L.frame j = L'.frame k ∧ L.raw j = L'.raw k ∧ output L j = output L' k
  reg : ∀ s, TreeCount.known L.birth s i.val = TreeCount.known L'.birth s i'.val

theorem flip (p : Prefix L L' i i') : Prefix L' L i' i where
  time := p.time.symm
  kind := p.kind.symm
  slot := p.slot.symm
  top := p.top.symm
  old := by
    intro j k eq hj
    have lt : k.val < i.val := by rw [← eq,p.time]; exact hj
    obtain ⟨a,b,c⟩ := p.old k j eq.symm lt
    exact ⟨a.symm,b.symm,c.symm⟩
  reg := fun s => (p.reg s).symm

theorem earlier_subset (p : Prefix L L' i i') :
    HybridFreezeCount.earlier L i ⊆ HybridFreezeCount.earlier L' i' := by
  intro d hd
  obtain ⟨j,hj,hh⟩ := mem_biUnion.mp hd
  have lt := (mem_filter.mp hj).2
  have lt' : j.val < i'.val := by rw [← p.time]; exact lt
  let k : Fin n := ⟨j.val,lt'.trans i'.isLt⟩
  obtain ⟨f,r,e⟩ := p.old j k rfl lt
  have hp : HybridFreeze.parent L j = HybridFreeze.parent L' k := by
    funext a
    simp only [HybridFreeze.parent,f,r,p.slot,p.top]
  refine mem_biUnion.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,lt'⟩,?_⟩
  rw [HybridFreeze.prior, p.kind, e, r, f, hp] at hh
  exact hh

variable {iv : State}

theorem same_starts (p : Prefix L L' i i') (s : Layout iv L) (s' : Layout iv L')
    (nonlevel : L.frame i ≠ .level) : L.starts = L'.starts := by
  have hl : depths.length ≤ i.val := Nat.le_of_not_lt (fun h => nonlevel ((s.initial i).mpr h))
  have he : header iv L = header iv L' := by
    funext j
    have a := j.isLt.trans_le hl
    have b : j.val < i'.val := by rw [← p.time]; exact a
    rw [header, dite_eq_left (a.trans i.isLt),header,dite_eq_left (b.trans i'.isLt)]
    exact (p.old _ _ rfl a).2.2
  rw [s.source,s'.source,he]

theorem same_targets (p : Prefix L L' i i') (s : Layout iv L) (s' : Layout iv L') :
    targets L (masks iv L) i = targets L' (masks iv L') i' := by
  rw [targets,targets,← p.kind]
  split
  · exact masks_visible iv L L' i i' p.time (fun j k e lt => (p.old j k e lt).2.2)
  · have eq : HybridFreezeCount.earlier L i = HybridFreezeCount.earlier L' i' :=
      Subset.antisymm (earlier_subset p) (earlier_subset (flip p))
    have hs := same_starts p s s' (by assumption)
    have hx : extra L i = extra L' i' := by
      rw [extra,extra,hs,p.kind]
      cases L'.frame i' <;> simp only [link,Bool.false_eq_true,↓reduceIte,p.reg]
    rw [eq,hx]

variable {Y : Type} {K : ℕ} {len : Tape Y State K → ℕ}
  {logs : ∀ w, Log S B State (len w)}

/-- A non-work-final query history reads the tape in order. The auxiliary
coins may include the independent work finals and the permutation tape.
This condition is about individual input rows, with no mention of target
sets or of the stopping event. -/
structure Online (len : Tape Y State K → ℕ) (logs : ∀ w, Log S B State (len w)) : Prop where
  budget : ∀ w, len w ≤ K
  out : ∀ w i, output (logs w) i = w.1.2 ⟨i.val,i.isLt.trans_le (budget w)⟩
  slot : ∀ w w', (logs w).slot = (logs w').slot
  top : ∀ w w', (logs w).top = (logs w').top
  live : ∀ w w' k, k < K → past w k = past w' k → (k < len w ↔ k < len w')
  row : ∀ w w' (i : Fin (len w)) (j : Fin (len w')),
    i.val = j.val → past w i.val = past w' i.val →
    (logs w).frame i = (logs w').frame j ∧ (logs w).raw i = (logs w').raw j
  reg : ∀ w w' k, k < K → past w k = past w' k → ∀ s,
    TreeCount.known (logs w).birth s k = TreeCount.known (logs w').birth s k

theorem answers (run : Online len logs) (w : Tape Y State K) (i : Fin (len w)) :
    output (logs w) i = (swapAt i.val w).2 := by
  have h := i.isLt.trans_le (run.budget w)
  rw [run.out,swapAt,dite_eq_left h]
  rfl

theorem swap_prefix (run : Online len logs) {k : ℕ} (hk : k < K)
    (x : Other Y State K) (u v : State)
    (hu : k < len ((swapAt k).symm (x,u))) (hv : k < len ((swapAt k).symm (x,v))) :
    Prefix (logs ((swapAt k).symm (x,u))) (logs ((swapAt k).symm (x,v))) ⟨k,hu⟩ ⟨k,hv⟩ where
  time := rfl
  kind := (run.row _ _ ⟨k,hu⟩ ⟨k,hv⟩ rfl (past_eq hk x u v le_rfl)).1
  slot := run.slot _ _
  top := run.top _ _
  old := by
    intro i j e lt
    have h : i.val < k := lt
    obtain ⟨f,r⟩ := run.row _ _ i j e (past_eq hk x u v h.le)
    refine ⟨f,r,?_⟩
    have ee := congrArg (fun a => a.2 (⟨i.val,h⟩ : Fin k))
      (past_eq hk x u v (j:=k) le_rfl)
    rw [run.out,run.out]
    simp only [past,dite_eq_left (h.trans hk)] at ee
    exact ee.trans (congrArg _ (Fin.ext e))
  reg := run.reg _ _ k hk (past_eq hk x u v le_rfl)

/-- The known-answer data suffice to compute the current padded targets,
even on a tape for which no query is made at this index. -/
theorem predictable (run : Online len logs) (shape : ∀ w, Layout iv (logs w))
    (k : ℕ) (hk : k < K) (x : Other Y State K) (u v : State) :
    let F := fun w => HybridTargetsCost.padded (targets (logs w) (masks iv (logs w))) k
    F ((swapAt k).symm (x,u)) = F ((swapAt k).symm (x,v)) := by
  intro F
  have hl := run.live _ _ k hk (past_eq hk x u v le_rfl)
  unfold F HybridTargetsCost.padded
  by_cases hu : k < len ((swapAt k).symm (x,u))
  · have hv := hl.mp hu
    rw [dite_eq_left hu,dite_eq_left hv]
    exact same_targets (swap_prefix run hk x u v hu hv) (shape _) (shape _)
  · rw [dite_eq_right hu,dite_eq_right (mt hl.mpr hu)]

/-- The probability estimate on an actual finite uniform tape. Previsible
targets and the fresh coordinate equivalences are now conclusions. -/
theorem expected [Fintype Y] (run : Online len logs) (N U : Tape Y State K → ℕ)
    (shape : ∀ w, Layout iv (logs w))
    (regs : ∀ w s, (TreeCount.known (logs w).birth s (len w)).card ≤ N w + U w) :
    ProductAverage.prob (fun w => ¬ Ready iv (logs w)) ≤
      (∑ w, (((len w).choose 2 + len w * (N w + U w) + len w * 212990 : ℕ) : ℚ) / (2^256 : ℚ))
        / Fintype.card (Tape Y State K) :=
  HybridTargetsFrame.expected iv K len N U logs swapAt run.budget shape regs
    (answers run) (predictable run shape)

/-- Specialize the general path discrepancy estimate using the concrete
masks, an actual online tape and the cardinality of a compression state. -/
theorem frozen [Fintype Y] {V : Type} (run : Online len logs) (N U : Tape Y State K → ℕ)
    (blocks : S → ℕ) (decode : S → List Bool → List B → Option V)
    (shape : ∀ w, Layout iv (logs w))
    (regs : ∀ w s, (TreeCount.known (logs w).birth s (len w)).card ≤ N w + U w)
    (parse : ∀ w, Ready iv (logs w) → Parsed (logs w)) :
    ProductAverage.prob (fun w =>
      HybridFreezeCost.Failure (logs w) (masks iv (logs w)) blocks decode) ≤
      (∑ w, (((len w).choose 2 + len w * (N w + U w) + len w * 212990 : ℕ) : ℚ) / (2^256 : ℚ))
        / Fintype.card (Tape Y State K) := by
  have he : (Fintype.card State : ℚ) = 2^256 := by
    rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [← he]
  refine HybridFreezeCost.expected K len N U logs (fun w => masks iv (logs w)) blocks
    decode swapAt run.budget (fun w c => parse w (ready iv _ (shape w) c)) ?_
    (fun w i _ => masks_le iv _ i) regs (answers run) (predictable run shape)
  intro w
  rw [(shape w).source]
  apply starts_le

end CST2.HybridTargetsTape
#print axioms CST2.HybridTargetsTape.flip
#print axioms CST2.HybridTargetsTape.earlier_subset
#print axioms CST2.HybridTargetsTape.same_starts
#print axioms CST2.HybridTargetsTape.same_targets
#print axioms CST2.HybridTargetsTape.answers
#print axioms CST2.HybridTargetsTape.swap_prefix
#print axioms CST2.HybridTargetsTape.predictable
#print axioms CST2.HybridTargetsTape.expected
#print axioms CST2.HybridTargetsTape.frozen