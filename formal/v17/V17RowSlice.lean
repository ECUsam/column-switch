import V17RowDefs

/-! Conditional rank increments. A singleton controls the first
dependent direction, and the affine line controls the second. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.V17Row
open V16Tail ProductAverage
set_option maxHeartbeats 2700000
set_option maxRecDepth 7000
open V16Lists V17Core Real

variable {F : Type} [Field F] {k : ℕ}

def missed (u v w : Fin k → F) := ¬ ((v = u ∧ w ≠ u) ∨ wide (v-u) (w-u))

theorem span {u v w : Fin k → F} (h : v ≠ u) (h' : ¬ wide (v-u) (w-u)) :
    ∃ s : F, w = u + s • (v-u) := by
  let x := v-u
  let y := w-u
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (sub_ne_zero.mpr h)
  change x i ≠ 0 at hi
  refine ⟨y i / x i,?_⟩
  apply sub_eq_iff_eq_add'.mp
  funext j
  change y j = y i / x i * x j
  rw [div_mul_eq_mul_div, eq_div_iff hi, mul_comm (y j), mul_comm (y i)]
  exact by_contra fun hm => h' ⟨i,j,hm⟩

theorem single {X : Type} (R : Finset X) (P : X → Prop) (u : X) (h : ∀ x, P x → x = u) :
    (R.filter P).card ≤ 1 :=
  card_le_one.mpr fun x hx y hy => (h x (mem_filter.mp hx).2).trans (h y (mem_filter.mp hy).2).symm

variable {a : Sheet}

theorem cap_line (ok : Ready a) (u v : Fin a.k → F)
    (R : Finset (Fin a.k → F)) (hr : admissible a R) :
    (R.filter (missed u v)).card ≤ a.p.b := by
  by_cases h : v = u
  · exact (single R _ u fun _ hw => by_contra fun hn => hw (.inl ⟨h,hn⟩)).trans ok.table.1.b
  by_contra! gt
  obtain ⟨g,sub,hg⟩ := exists_subset_card_eq gt.le
  apply hr.2 g (sub.trans (filter_subset _ _)) hg
  refine ⟨u,v-u,sub_ne_zero.mpr h,?_⟩
  intro w hw
  exact span h (fun hd => (mem_filter.mp (sub hw)).2 (.inr hd))

variable [Fintype F] {x : Fin a.n → F} {r : Row F a.n a.d} {y : F}
    {p f : ℝ} {m : (Fin a.k → F) → ℝ}
    (ok : Ready a) (s : Slice (admissible a) (response a x r y) (fee a x r) p f m)

include s in
theorem small (P : (Fin a.k → F) → Prop)
    (h : ∀ R, admissible a R → (R.filter P).card ≤ a.p.b) :
    p * (∑ w, if P w then m w else 0) ≤ a.p.b / (a.p.m:ℝ) := by
  have t := s.cap P ((a.p.b:ℝ)/a.p.m) 0 1 zero_le_one (by
    intro R hr
    rw [one_mul,zero_mul,add_zero,hr.1]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (h R hr)) (Nat.cast_nonneg _))
  simpa only [one_mul,zero_mul,add_zero] using t

def same (a : Sheet) (x : Fin a.n → F) (r : Row F a.n a.d) (u v : Fin a.k → F) :=
  view x v r.1 = view x u r.1

include s ok in
theorem coincidence (u : Fin a.k → F) :
    (beta a:ℝ) * p * (∑ v, if same a x r u v then m v else 0) ≤ f := by
  have hb : (0:ℝ) ≤ beta a := by exact_mod_cast ok.weight
  have t := s.cap (same a x r u) 0 1 (beta a) hb (by
    intro R _
    rw [one_mul,zero_add,fee]
    refine div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) hb) (Nat.cast_nonneg _)
    let S := R.filter (same a x r u)
    by_cases h : S.Nonempty
    · obtain ⟨z,hz⟩ := h
      apply le_trans _ (le_sup (f:=fun v => (R.filter fun i => view x i r.1 = view x v r.1).card)
        (mem_filter.mp hz).1)
      have he : view x z r.1 = view x u r.1 := (mem_filter.mp hz).2
      exact card_le_card fun i hi => mem_filter.mpr
        ⟨(mem_filter.mp hi).1,Eq.trans (mem_filter.mp hi).2 he.symm⟩
    · change S.card ≤ _
      rw [not_nonempty_iff_eq_empty.mp h,card_empty]
      exact Nat.zero_le _)
  simpa only [one_mul,zero_add] using t

end CST2.V17Row
