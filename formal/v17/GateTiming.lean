import GatePath

/-! The ledger uses decisions at slot i before its answer. Only the
previously read gate and work words need to be remembered. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.GateTiming
open GateReceipt GateOrder GatePath FreshOrder
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
variable {J P S : Type} [DecidableEq J] {Y : J → Type} {t : ℕ}
    (M : Machine Y S) (s : S) (D : Codec P Y)

def run (t : ℕ) (x : ∀ j, Y j) := path (book M s x D t)

structure Recall : Prop where
  prior : ∀ n x y, (history M n s).r x y → ∀ m < n, (history M m s).r x y
  gate : ∀ n x y, (history M n s).r x y → ∀ a, D.gate a ∈ keys M x n s →
    (D.challenge a (x (D.gate a))).1 = (D.challenge a (y (D.gate a))).1
  work : ∀ n x y, (history M n s).r x y → ∀ c u, D.work c u ∈ keys M x n s →
    (D.digest c u (x (D.work c u))).1 = (D.digest c u (y (D.work c u))).1

variable {x y : ∀ j, Y j} {i j : Fin t}

theorem past (h : Recall M s D) (hxy : (history M i.val s).r x y) (hj : j < i) :
    slot M s x D j.val = slot M s y D j.val :=
  same M s x D (h.prior _ x y hxy _ hj)

theorem old_label (h : Recall M s D) (hxy : (history M i.val s).r x y) (hj : j < i) :
    (run M s D t x).label j = (run M s D t y).label j := by
  have e := past M s D h hxy hj
  change label (book M s x D t) j = label (book M s y D t) j
  have eq : (book M s x D t).atKey j = (book M s y D t).atKey j := e
  unfold label
  rw [← eq]
  cases he : (book M s x D t).atKey j with
  | gate a =>
    exact h.gate _ x y hxy a ((previous_gate M s x D i a).mp ⟨j,hj,he⟩)
  | _ => rfl

theorem old_kinds (h : Recall M s D) (hxy : (history M i.val s).r x y) (hj : j < i) :
    (j ∈ (run M s D t x).gates ↔ j ∈ (run M s D t y).gates) ∧
    (j ∈ (run M s D t x).work ↔ j ∈ (run M s D t y).work) := by
  have he : (book M s x D t).atKey j = (book M s y D t).atKey j := past M s D h hxy hj
  change (j ∈ gates _ ↔ j ∈ gates _) ∧ (j ∈ work _ ↔ j ∈ work _)
  simp only [gates,work,mem_filter,he,iff_self,and_self]

theorem earlier_targets (h : Recall M s D) (hxy : (history M i.val s).r x y) (hj : j ≤ i) :
    GateMatch.targets (run M s D t x) j = GateMatch.targets (run M s D t y) j := by
  ext c
  simp only [GateMatch.targets,mem_image,mem_filter,mem_union]
  apply exists_congr
  intro k
  by_cases hk : k < j
  · have hl := lt_of_lt_of_le hk hj
    rw [(old_kinds M s D h hxy hl).1,(old_kinds M s D h hxy hl).2,old_label M s D h hxy hl]
  · simp [hk]

theorem gate_step (h : Recall M s D) (i : Fin t) (x y : ∀ j, Y j)
    (hxy : (history M i.val s).r x y) :
    (i ∈ (run M s D t x).gates ↔ i ∈ (run M s D t y).gates) ∧
    GateMatch.targets (run M s D t x) i = GateMatch.targets (run M s D t y) i := by
  refine ⟨?_,earlier_targets M s D h hxy le_rfl⟩
  have he : (book M s x D t).atKey i = (book M s y D t).atKey i := same M s x D hxy
  change i ∈ gates (book M s x D t) ↔ i ∈ gates (book M s y D t)
  simp only [gates,mem_filter,he]

theorem work_step (h : Recall M s D) (i : Fin t) (x y : ∀ j, Y j)
    (hxy : (history M i.val s).r x y) :
    (i ∈ (run M s D t x).work ↔ i ∈ (run M s D t y).work) ∧
    (i ∈ (run M s D t x).work →
      GateMatch.eligible (run M s D t x) i = GateMatch.eligible (run M s D t y) i ∧
      ∀ j ∈ GateMatch.eligible (run M s D t x) i,
        (run M s D t x).η j = (run M s D t y).η j ∧
        (run M s D t x).g j = (run M s D t y).g j) := by
  have he : (book M s x D t).atKey i = (book M s y D t).atKey i := same M s x D hxy
  constructor
  · change i ∈ work (book M s x D t) ↔ i ∈ work (book M s y D t)
    simp only [work,mem_filter,he]
  intro hw
  obtain ⟨c,u,hw⟩ := (mem_filter.mp hw).2
  have ew : (run M s D t x).label i = (run M s D t y).label i := by
    change label (book M s x D t) i = label (book M s y D t) i
    simp only [label,← he,hw]
  constructor
  · ext j
    simp only [GateMatch.eligible,GateMatch.irregular,mem_filter]
    by_cases hj : j < i
    · rw [(old_kinds M s D h hxy hj).1,old_label M s D h hxy hj,ew,
        earlier_targets M s D h hxy hj.le]
    · simp [hj]
  · intro j hj
    have e : (book M s x D t).atKey j = (book M s y D t).atKey j :=
      past M s D h hxy (mem_filter.mp hj).2.1
    have ep : price (book M s x D t) j = price (book M s y D t) j := by
      unfold price
      rw [e]
      rfl
    exact ⟨congrArg Prod.fst ep,congrArg Prod.snd ep⟩

def lowEquiv (c : Digest) (u : Nonce) : Y (D.work c u) ≃ Nonce × Fin (2^192) where
  toFun z := D.parts (D.digest c u z).1
  invFun p := (D.digest c u).symm (D.parts.symm p,0)
  left_inv z := by
    apply (D.digest c u).injective
    simp only [Equiv.apply_symm_apply,Equiv.symm_apply_apply]
    exact Prod.ext rfl (Subsingleton.elim _ _)
  right_inv p := by simp

theorem labels (i : Fin t) (x : ∀ j, Y j) (hg : i ∈ (run M s D t x).gates) :
    FreshLedger.exposed M s i.val x (fun w => (run M s D t w).label i) := by
  obtain ⟨a,ha⟩ := (mem_filter.mp hg).2
  refine ⟨D.gate a,((at_gate M s x D _ a).mp ha).2,D.rest a,D.pos a,D.challenge a,?_⟩
  intro w hw
  have e : (book M s w D t).atKey i = .gate a := (same M s x D hw).symm.trans ha
  change label (book M s w D t) i = _
  rw [label,e]
  rfl

theorem lows (i : Fin t) (x : ∀ j, Y j) (hw : i ∈ (run M s D t x).work) :
    FreshLedger.exposed M s i.val x (fun w => (run M s D t w).low i) := by
  obtain ⟨c,u,he⟩ := (mem_filter.mp hw).2
  refine ⟨D.work c u,((at_work M s x D _ c u).mp he).2,2^192,by decide +kernel,
    lowEquiv D c u,?_⟩
  intro w hy
  have e : (book M s w D t).atKey i = .work c u := (same M s x D hy).symm.trans he
  change result (book M s w D t) i = _
  rw [result,e]
  exact (D.little _).symm

end CST2.GateTiming
#print axioms CST2.GateTiming.past
#print axioms CST2.GateTiming.old_label
#print axioms CST2.GateTiming.old_kinds
#print axioms CST2.GateTiming.earlier_targets
#print axioms CST2.GateTiming.gate_step
#print axioms CST2.GateTiming.work_step
#print axioms CST2.GateTiming.labels
#print axioms CST2.GateTiming.lows
