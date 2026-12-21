import TreeFreeze
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic

/-! Appendix B.2. Count targets at the time each fresh input is drawn.
The number of (distinct) queried inputs and registrations can depend on
the completed execution. Only the current set of targets must be
independent of the current fresh coordinate, not the final budgets. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.TreeCount
open TreeFreeze ProductAverage
variable {S B D : Type} [DecidableEq S] [DecidableEq D]
variable {M : ℕ} (L : Fin M → Entry S B D) (slot : B → Bool → D)

/-- One target per older query. At an equal address take the old digest.
At a parent address the path bit decides which slot to use. -/
def earlier (i : Fin M) : Finset D :=
  (univ.filter (fun j : Fin M => j < i ∧
    ((L i).addr = (L j).addr ∨ ∃ x : Bool, (L i).addr = child (L j).addr x))).image
    fun j => if (L i).addr = (L j).addr then (L j).out
             else slot (L j).body ((L i).addr.2.headD false)

omit [DecidableEq D] [DecidableEq S] in
theorem child_ne (a : Address S) (x : Bool) : child a x ≠ a := by
  intro h
  have e := congrArg (fun z : Address S => z.2.length) h
  simp [child] at e

theorem earlier_card (i : Fin M) : (earlier L slot i).card ≤ i.val := by
  let c := univ.filter (fun j : Fin M => j < i ∧
    ((L i).addr = (L j).addr ∨ ∃ x : Bool, (L i).addr = child (L j).addr x))
  have maps : Set.MapsTo Fin.val (c : Set (Fin M)) (range i.val) := by
    intro j hj
    exact mem_range.mpr (mem_filter.mp hj).2.1
  have h := card_le_card_of_injOn Fin.val maps Fin.val_injective.injOn
  rw [card_range] at h
  exact card_image_le.trans h

variable [Fintype D] (birth : S → D → ℕ)

def known (s : S) (k : ℕ) : Finset D :=
  univ.filter fun h => birth s h ≤ k

def targets (i : Fin M) : Finset D :=
  earlier L slot i ∪
    if (L i).addr.2 = [] then known birth (L i).addr.1 i.val else ∅

/-- Every failure concretely identified in the path proof is a hit. -/
theorem covered (bad : Bad L slot birth) :
    ∃ i : Fin M, (L i).out ∈ targets L slot birth i := by
  rcases bad with ⟨j,i,lt,ha,hh⟩|⟨j,i,x,lt,ha,hh⟩|⟨i,hw,h⟩
  · refine ⟨i,mem_union.mpr (.inl (mem_image.mpr ⟨j,?_,?_⟩))⟩
    · exact mem_filter.mpr ⟨mem_univ _,lt,.inl ha⟩
    · rw [ite_eq_left ha,hh]
  · refine ⟨i,mem_union.mpr (.inl (mem_image.mpr ⟨j,?_,?_⟩))⟩
    · exact mem_filter.mpr ⟨mem_univ _,lt,.inr ⟨x,ha⟩⟩
    · have hn : (L i).addr ≠ (L j).addr := ha ▸ child_ne (L j).addr x
      rw [ite_eq_right hn,ha,hh]
      rfl
  · refine ⟨i,mem_union.mpr (.inr ?_)⟩
    rw [ite_eq_left hw]
    exact mem_filter.mpr ⟨mem_univ _,h⟩

theorem target_card (R : ℕ) (regs : ∀ s, (known birth s M).card ≤ R) (i : Fin M) :
    (targets L slot birth i).card ≤ i.val + R := by
  unfold targets
  refine (card_union_le _ _).trans (Nat.add_le_add (earlier_card L slot i) ?_)
  split
  · refine le_trans (card_le_card ?_) (regs (L i).addr.1)
    intro d hd
    exact mem_filter.mpr ⟨mem_univ _,le_trans (mem_filter.mp hd).2 (Fin.isLt i).le⟩
  · simp

/-- Positions after the final query have empty target sets. -/
def padded (k : ℕ) : Finset D :=
  if hi : k < M then targets L slot birth ⟨k,hi⟩ else ∅

omit [DecidableEq S] [DecidableEq D] [Fintype D] in
theorem triangular (m r : ℕ) :
    (∑ i ∈ range m, (i+r)) = m.choose 2 + m*r := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih,Nat.succ_mul,Nat.choose_succ_succ,Nat.choose_one_right]
    change m.choose 2 + m*r + (m+r) = m + m.choose 2 + (m*r+r)
    ac_rfl

theorem path_cost (K R : ℕ) (hm : M ≤ K) (regs : ∀ s, (known birth s M).card ≤ R) :
    (∑ k ∈ range K, (padded L slot birth k).card) ≤ M.choose 2 + M*R := by
  calc
    _ = ∑ k ∈ range M, (padded L slot birth k).card := by
      symm
      refine sum_subset (range_mono hm) ?_
      intro i _ h
      rw [mem_range] at h
      simp only [padded,dite_eq_right h,card_empty]
    _ ≤ ∑ k ∈ range M, (k+R) := by
      refine sum_le_sum ?_
      intro i h
      rw [padded,dite_eq_left (mem_range.mp h)]
      exact target_card L slot birth R regs _
    _ = _ := triangular M R

variable {Ω X : Type} [Fintype Ω] [Fintype X]

/-- A fresh, finite uniform coordinate can be exposed last in counting
each query. The target set is fixed when that coordinate alone varies. -/
theorem draw_count [Nonempty D] (e : Ω ≃ X × D) (T : Ω → Finset D)
    (prior : ∀ x u v, T (e.symm (x,u)) = T (e.symm (x,v))) :
    (univ.filter (fun w => (e w).2 ∈ T w)).card * Fintype.card D ≤
      ∑ w, (T w).card := by
  let B' := fun x => T (e.symm (x,Classical.arbitrary D))
  have ht : ∀ x u, T (e.symm (x,u)) = B' x := fun x u => prior x u _
  let F := fun x => (B' x).image (Prod.mk x)
  let H := univ.filter (fun w => (e w).2 ∈ T w)
  have maps : Set.MapsTo e (H : Set Ω) (univ.biUnion F) := by
    intro w hw
    have hh : (e w).2 ∈ B' (e w).1 := by
      rw [← ht (e w).1 (e w).2,Prod.mk.eta,Equiv.symm_apply_apply]
      exact (mem_filter.mp hw).2
    exact mem_biUnion.mpr ⟨(e w).1,mem_univ _,mem_image.mpr ⟨(e w).2,hh,rfl⟩⟩
  have h : H.card ≤ ∑ x, (B' x).card :=
    (card_le_card_of_injOn e maps e.injective.injOn).trans
      (card_biUnion_le.trans (sum_le_sum (fun _ _ => card_image_le)))
  refine le_trans (Nat.mul_le_mul_right _ h) (le_of_eq ?_)
  rw [← Equiv.sum_comp e.symm (fun w => (T w).card), Fintype.sum_prod_type, sum_mul]
  apply sum_congr rfl
  intro x _
  simp only [ht,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,mul_comm]

variable (K : ℕ) (m : Ω → ℕ) (lines : ∀ w, Fin (m w) → Entry S B D)
  (reg : Ω → S → D → ℕ) (e : ℕ → Ω ≃ X × D)

/-- Count over full executions. The log length may be a stopping time.
The tape identification and previsibility are explicit inputs. -/
theorem count_bad [Nonempty D] (R : Ω → ℕ) (hm : ∀ w, m w ≤ K)
    (regs : ∀ w s, (known (reg w) s (m w)).card ≤ R w)
    (out : ∀ w (i : Fin (m w)), (lines w i).out = (e i.val w).2)
    (prior : ∀ k, k < K → ∀ x u v,
      let T := fun w => padded (lines w) slot (reg w) k
      T ((e k).symm (x,u)) = T ((e k).symm (x,v))) :
    (univ.filter (fun w => Bad (lines w) slot (reg w))).card * Fintype.card D ≤
      ∑ w, ((m w).choose 2 + m w * R w) := by
  let T := fun k w => padded (lines w) slot (reg w) k
  let hits := fun k => univ.filter (fun w => (e k w).2 ∈ T k w)
  let bad := univ.filter (fun w => Bad (lines w) slot (reg w))
  have sub : bad ⊆ (range K).biUnion hits := by
    intro w hw
    obtain ⟨i,hi⟩ := covered (lines w) slot (reg w) (mem_filter.mp hw).2
    refine mem_biUnion.mpr ⟨i.val,mem_range.mpr (lt_of_lt_of_le i.isLt (hm w)),
      mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    rw [out w i] at hi
    simpa only [T,padded,dite_eq_left i.isLt] using hi
  refine le_trans (Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)) ?_
  rw [sum_mul]
  calc
    _ ≤ ∑ k ∈ range K, ∑ w, (T k w).card :=
      sum_le_sum fun k hk => draw_count (e k) (T k) (prior k (mem_range.mp hk))
    _ = ∑ w, ∑ k ∈ range K, (T k w).card := sum_comm
    _ ≤ _ := sum_le_sum fun w _ => path_cost (lines w) slot (reg w) K (R w) (hm w) (regs w)

/-- Appendix B.2. N and U bound the registrations of each specification.
They and the number m of tree inputs remain inside the expectation. -/
theorem expected [Nonempty D] (N U : Ω → ℕ) (hm : ∀ w, m w ≤ K)
    (regs : ∀ w s, (known (reg w) s (m w)).card ≤ N w + U w)
    (out : ∀ w (i : Fin (m w)), (lines w i).out = (e i.val w).2)
    (prior : ∀ k, k < K → ∀ x u v,
      let T := fun w => padded (lines w) slot (reg w) k
      T ((e k).symm (x,u)) = T ((e k).symm (x,v))) :
    prob (fun w => Bad (lines w) slot (reg w)) ≤
      (∑ w, (((m w).choose 2 + m w * (N w + U w) : ℕ) : ℚ) / Fintype.card D)
         / Fintype.card Ω := by
  unfold prob
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← sum_div]
  apply (le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr
  rw [← Nat.cast_mul, ← Nat.cast_sum]
  exact Nat.cast_le.mpr (count_bad slot K m lines reg e (fun w => N w + U w) hm regs out prior)

/-- One row per assigned stream or externally arrived object. Each
specification has at most one root in that row. The time counts tree
inputs already queried. Rows need not be sorted and can repeat roots. -/
abbrev Registers (S D : Type) (r : ℕ) := Fin r → S → Option (ℕ × D)

variable {r : ℕ}

def times (bound : ℕ) (A : Registers S D r) (s : S) (h : D) : Finset ℕ :=
  (range (bound+1)).filter (fun k => ∃ i, A i s = some (k,h))

def first (bound : ℕ) (A : Registers S D r) (s : S) (h : D) : ℕ :=
  let t := times bound A s h
  if ht : t.Nonempty then t.min' ht else bound+1

omit [DecidableEq S] in
theorem first_iff (A : Registers S D r) (s : S) (h : D) {k : ℕ} (hk : k ≤ M) :
    h ∈ known (first M A) s k ↔ ∃ i, ∃ t ≤ k, A i s = some (t,h) := by
  rw [known,mem_filter]
  let ts := times M A s h
  constructor
  · rintro ⟨_,ht⟩
    by_cases hn : ts.Nonempty
    · have hu : ts.min' hn ≤ k := by
        unfold first at ht
        dsimp only at ht
        rwa [dite_eq_left hn] at ht
      obtain ⟨i,hi⟩ := (mem_filter.mp (min'_mem ts hn)).2
      exact ⟨i,_,hu,hi⟩
    · unfold first at ht
      dsimp only at ht
      rw [dite_eq_right hn] at ht
      omega
  · rintro ⟨i,t,ht,hi⟩
    have hm : t ∈ ts := mem_filter.mpr ⟨mem_range.mpr (by omega),i,hi⟩
    have hn : ts.Nonempty := ⟨t,hm⟩
    refine ⟨mem_univ _,?_⟩
    unfold first
    dsimp only
    rw [dite_eq_left hn]
    exact (min'_le ts t hm).trans ht

omit [DecidableEq S] in
theorem registration_cap [Nonempty D] (M : ℕ) (A : Registers S D r) (s : S) :
    (known (first M A) s M).card ≤ r := by
  let f := fun i => ((A i s).getD (0,Classical.arbitrary D)).2
  have sub : known (first M A) s M ⊆ univ.image f := by
    intro h hh
    obtain ⟨i,t,_,hi⟩ := (first_iff A s h le_rfl).mp hh
    refine mem_image.mpr ⟨i,mem_univ _,?_⟩
    simp only [f,hi,Option.getD_some]
  have le := (card_le_card sub).trans card_image_le
  simpa only [card_univ,Fintype.card_fin] using le

/-- A single event over every specification, root, position and accepted
value. This includes repeated openings and adaptively chosen positions. -/
def Discrepancy {V : Type} (decode : S → List Bool → B → Option V) : Prop :=
  ∃ s root route b v, Path L slot M (s,[]) root route b ∧
    decode s route b = some v ∧ frozen L slot birth (decode s route) s root route ≠ some v

omit [Fintype D] in
theorem all_paths {V : Type} (decode : S → List Bool → B → Option V)
    (bad : Discrepancy L slot birth decode) : Bad L slot birth := by
  obtain ⟨s,h,path,b,v,auth,canon,ne⟩ := bad
  exact (freeze L slot birth (decode s path) s h path b v auth canon).resolve_left ne

/-- An ordered log with N protocol registrations and U external inputs.
The coverage is simultaneous, with no union bound over accepted paths. -/
theorem registered [Nonempty D] {V : Type} (decode : S → List Bool → B → Option V)
    (N U : Ω → ℕ) (A : ∀ w, Registers S D (N w + U w)) (hm : ∀ w, m w ≤ K)
    (out : ∀ w (i : Fin (m w)), (lines w i).out = (e i.val w).2)
    (prior : ∀ k, k < K → ∀ x u v,
      let T := fun w => padded (lines w) slot (first (m w) (A w)) k
      T ((e k).symm (x,u)) = T ((e k).symm (x,v))) :
    prob (fun w => Discrepancy (lines w) slot (first (m w) (A w)) decode) ≤
      (∑ w, (((m w).choose 2 + m w * (N w + U w) : ℕ) : ℚ) / Fintype.card D)
         / Fintype.card Ω := by
  refine le_trans ?_ (expected slot K m lines (fun w => first (m w) (A w))
    e N U hm (fun w => registration_cap (m w) (A w)) out prior)
  unfold prob
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro w hw
  exact mem_filter.mpr ⟨mem_univ _,all_paths _ _ _ _ (mem_filter.mp hw).2⟩

end CST2.TreeCount
#print axioms CST2.TreeCount.child_ne
#print axioms CST2.TreeCount.earlier_card
#print axioms CST2.TreeCount.covered
#print axioms CST2.TreeCount.target_card
#print axioms CST2.TreeCount.triangular
#print axioms CST2.TreeCount.path_cost
#print axioms CST2.TreeCount.draw_count
#print axioms CST2.TreeCount.count_bad
#print axioms CST2.TreeCount.expected
#print axioms CST2.TreeCount.first_iff
#print axioms CST2.TreeCount.registration_cap
#print axioms CST2.TreeCount.all_paths
#print axioms CST2.TreeCount.registered
