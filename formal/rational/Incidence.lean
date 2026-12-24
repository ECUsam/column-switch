import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! The incidence part of Lemma 4.2, as a finite cardinality inequality.
The point witnessing a failure may depend on the entire seed. Records
having the same direction are never counted as distinct directions. -/

open Finset
open scoped Classical
noncomputable section
namespace CST2.Incidence

variable {R D X T Y : Type} [Fintype T]

/-- A bad seed has some point with at least m distinct incident directions. -/
def bad (S : Finset R) (dir : R → D) (onLine : T → R → Y → Prop) (m : ℕ) : Finset T :=
  univ.filter fun t => ∃ y, m ≤ ((S.filter fun i => onLine t i y).image dir).card

/-- Charge only triples which acquire a common point after projection. -/
def charge (dir : R → D) (onOrig : R → X → Prop) (onLine : T → R → Y → Prop)
    (i j k : R) (t : T) : ℕ :=
  if dir i ≠ dir j ∧ dir i ≠ dir k ∧ dir j ≠ dir k ∧
    (¬ ∃ x, onOrig i x ∧ onOrig j x ∧ onOrig k x) ∧
    (∃ y, onLine t i y ∧ onLine t j y ∧ onLine t k y)
  then 1 else 0

/-- Deleting all records of at most d directions leaves at least m-d
records if we started from m distinct directions. -/
theorem outside_count (S : Finset R) (dir : R → D) (A : Finset D)
    {m d : ℕ} (hm : m ≤ (S.image dir).card) (hd : A.card ≤ d) :
    m - d ≤ (S.filter fun i => dir i ∉ A).card := by
  have hsub : S.image dir \ A ⊆ (S.filter fun i => dir i ∉ A).image dir := by
    intro v hv
    obtain ⟨hw,ha⟩ := mem_sdiff.mp hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,ha⟩,rfl⟩
  have hm' : m - d ≤ (S.image dir).card - A.card := by omega
  exact hm'.trans
    ((le_card_sdiff _ _).trans ((card_le_card hsub).trans card_image_le))

/-- Pointwise lower bounds restricted to a subcollection. -/
theorem lower_sum {U : Type} {S W : Finset U} (f : U → ℕ) {r c : ℕ}
    (sub : W ⊆ S) (hr : r ≤ W.card) (hf : ∀ x ∈ W, c ≤ f x) :
    r * c ≤ ∑ x ∈ S, f x := by
  calc
    _ ≤ W.card * c := Nat.mul_le_mul_right _ hr
    _ = ∑ _x ∈ W, c := by simp
    _ ≤ ∑ x ∈ W, f x := sum_le_sum hf
    _ ≤ _ := sum_le_sum_of_subset sub

omit [Fintype T] in
/-- Any two distinct directions among the incident records have at least
m-n choices of a third direction with no common original matrix. -/
theorem new_thirds (S : Finset R) (dir : R → D) (onOrig : R → X → Prop)
    (onLine : T → R → Y → Prop) (n m : ℕ) (hn : 2 ≤ n)
    (hunique : ∀ i ∈ S, ∀ j ∈ S, dir i ≠ dir j → ∀ x x',
      onOrig i x → onOrig j x → onOrig i x' → onOrig j x' → x = x')
    (hcap : ∀ x, ((S.filter fun i => onOrig i x).image dir).card ≤ n)
    (t : T) (y : Y) (hm : m ≤ ((S.filter fun i => onLine t i y).image dir).card)
    (i j : R) (hi : i ∈ S) (hj : j ∈ S) (hij : dir i ≠ dir j)
    (hiy : onLine t i y) (hjy : onLine t j y) :
    m - n ≤ ∑ k ∈ S, charge dir onOrig onLine i j k t := by
  obtain ⟨A,ha,ai,aj,ac⟩ : ∃ A : Finset D, A.card ≤ n ∧ dir i ∈ A ∧ dir j ∈ A ∧
      ∀ k ∈ S, (∃ x, onOrig i x ∧ onOrig j x ∧ onOrig k x) → dir k ∈ A := by
    by_cases hx : ∃ x, onOrig i x ∧ onOrig j x
    · obtain ⟨x,hix,hjx⟩ := hx
      refine ⟨_,hcap x,mem_image_of_mem dir (mem_filter.mpr ⟨hi,hix⟩),
        mem_image_of_mem dir (mem_filter.mpr ⟨hj,hjx⟩),?_⟩
      rintro k hk ⟨x',hix',hjx',hkx'⟩
      obtain rfl := hunique i hi j hj hij x x' hix hjx hix' hjx'
      exact mem_image_of_mem dir (mem_filter.mpr ⟨hk,hkx'⟩)
    · refine ⟨{dir i,dir j},card_le_two.trans hn,by simp,by simp,?_⟩
      rintro k _ ⟨x,hix,hjx,_⟩
      exact (hx ⟨x,hix,hjx⟩).elim
  have hcount := outside_count _ _ A hm ha
  rw [← Nat.mul_one (m-n)]
  refine lower_sum _ ((filter_subset _ _).trans (filter_subset _ _)) hcount ?_
  intro k hk
  obtain ⟨h,hnk⟩ := mem_filter.mp hk
  obtain ⟨hkS,hky⟩ := mem_filter.mp h
  have hik : dir i ≠ dir k := fun e => hnk (e ▸ ai)
  have hjk : dir j ≠ dir k := fun e => hnk (e ▸ aj)
  unfold charge
  rw [ite_eq_left ⟨hij,hik,hjk,fun w => hnk (ac k hkS w),⟨y,hiy,hjy,hky⟩⟩]

/-- A bad seed witnesses at least m(m-1)(m-n) ordered triples. -/
theorem many_triples (S : Finset R) (dir : R → D) (onOrig : R → X → Prop)
    (onLine : T → R → Y → Prop) (n m : ℕ) (hn : 2 ≤ n)
    (hunique : ∀ i ∈ S, ∀ j ∈ S, dir i ≠ dir j → ∀ x x',
      onOrig i x → onOrig j x → onOrig i x' → onOrig j x' → x = x')
    (hcap : ∀ x, ((S.filter fun i => onOrig i x).image dir).card ≤ n)
    (t : T) (ht : t ∈ bad S dir onLine m) :
    m * ((m - 1) * (m - n)) ≤ ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, charge dir onOrig onLine i j k t := by
  obtain ⟨y,hm⟩ := (mem_filter.mp ht).2
  refine lower_sum _ (filter_subset _ _) (hm.trans card_image_le) ?_
  intro i hi
  obtain ⟨hiS,hiy⟩ := mem_filter.mp hi
  have hcount := outside_count _ _ {dir i} hm (le_of_eq (card_singleton _))
  refine lower_sum _ ((filter_subset _ _).trans (filter_subset _ _)) hcount ?_
  intro j hj
  obtain ⟨h,hne⟩ := mem_filter.mp hj
  obtain ⟨hjS,hjy⟩ := mem_filter.mp h
  have hij : dir i ≠ dir j := fun e => hne (mem_singleton.mpr e.symm)
  exact new_thirds S dir onOrig onLine n m hn hunique hcap t y hm i j hiS hjS hij hiy hjy

/-- The bad point is chosen after seeing the seed. The exceptional
triples, by contrast, are fixed before the seed is counted. -/
theorem bound (S : Finset R) (dir : R → D) (onOrig : R → X → Prop)
    (onLine : T → R → Y → Prop) (n m Q b : ℕ) (hn : 2 ≤ n)
    (hunique : ∀ i ∈ S, ∀ j ∈ S, dir i ≠ dir j → ∀ x x',
      onOrig i x → onOrig j x → onOrig i x' → onOrig j x' → x = x')
    (hcap : ∀ x, ((S.filter fun i => onOrig i x).image dir).card ≤ n)
    (hrare : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, dir i ≠ dir j → dir i ≠ dir k → dir j ≠ dir k →
      (¬ ∃ x, onOrig i x ∧ onOrig j x ∧ onOrig k x) →
      Q * (univ.filter fun t => ∃ y, onLine t i y ∧ onLine t j y ∧ onLine t k y).card ≤
        b * Fintype.card T) :
    Q * m * (m - 1) * (m - n) * (bad S dir onLine m).card ≤
      b * S.card ^ 3 * Fintype.card T := by
  let w := charge dir onOrig onLine
  have hup (i : R) (hi : i ∈ S) (j : R) (hj : j ∈ S) (k : R) (hk : k ∈ S) :
      Q * (∑ t : T, w i j k t) ≤ b * Fintype.card T := by
    by_cases h : dir i ≠ dir j ∧ dir i ≠ dir k ∧ dir j ≠ dir k ∧
        (¬ ∃ x, onOrig i x ∧ onOrig j x ∧ onOrig k x)
    · obtain ⟨a,c,d,e⟩ := h
      have h' := hrare i hi j hj k hk a c d e
      rw [card_filter] at h'
      have hw (t : T) : w i j k t =
          if ∃ y, onLine t i y ∧ onLine t j y ∧ onLine t k y then 1 else 0 := by
        unfold w charge
        by_cases hy : ∃ y, onLine t i y ∧ onLine t j y ∧ onLine t k y
        · rw [ite_eq_left ⟨a,c,d,e,hy⟩,ite_eq_left hy]
        · rw [ite_eq_right (fun h => hy h.2.2.2.2),ite_eq_right hy]
      simpa only [hw] using h'
    · have hz (t : T) : w i j k t = 0 := by
        unfold w charge
        split
        · rename_i hw
          exact (h ⟨hw.1,hw.2.1,hw.2.2.1,hw.2.2.2.1⟩).elim
        · rfl
      simp [hz]
  have hlo : (bad S dir onLine m).card * (m * ((m-1) * (m-n))) ≤
      ∑ t : T, ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, w i j k t :=
    lower_sum _ (subset_univ _) (le_refl _) (many_triples S dir onOrig onLine n m hn hunique hcap)
  calc
    _ = Q * ((bad S dir onLine m).card * (m * ((m - 1) * (m - n)))) := by ring
    _ ≤ Q * (∑ t : T, ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, w i j k t) := Nat.mul_le_mul_left _ hlo
    _ = ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, Q * (∑ t : T, w i j k t) := by
      rw [sum_comm, Finset.mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm, Finset.mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_comm, Finset.mul_sum]
    _ ≤ ∑ _i ∈ S, ∑ _j ∈ S, ∑ _k ∈ S, b * Fintype.card T :=
      sum_le_sum fun i hi => sum_le_sum fun j hj => sum_le_sum (hup i hi j hj)
    _ = _ := by simp; ring

end CST2.Incidence

#print axioms CST2.Incidence.outside_count
#print axioms CST2.Incidence.lower_sum
#print axioms CST2.Incidence.new_thirds
#print axioms CST2.Incidence.many_triples
#print axioms CST2.Incidence.bound
