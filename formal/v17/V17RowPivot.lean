import V17RowMix
import V16Races
import Mathlib.Data.Fintype.Card

/-! A nonzero sampled pair of values with dependent projections
fixes a nonzero message annihilated at every other sampled index. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.V17Row
open V16Tail ProductAverage
set_option maxHeartbeats 390000
set_option maxRecDepth 7000

variable {F : Type} [Field F] {k n d : ℕ}

theorem vanish {x y : Fin k → F} (h : wide x y) {u v : F} (hu : u ≠ 0 ∨ v ≠ 0) :
    u • y - v • x ≠ 0 := by
  intro hz
  obtain ⟨i,j,det⟩ := h
  have eq (l : Fin k) : x l * v + y l * (-u) = x l * 0 + y l * 0 := by
    have hh : u*y l - v*x l = 0 := congrFun hz l
    linear_combination -hh
  have e := solve (a:=x i) (b:=y i) (c:=x j) (e:=y j)
    (fun hh => det (hh.trans (mul_comm _ _))) (eq i) (eq j)
  exact hu.elim (fun z => z (neg_eq_zero.mp e.2)) (fun z => z e.1)

def view (a : Fin n → F) (x : Fin k → F) (t : Fin d → Fin n) (i : Fin d) :=
  MotherRoot.row (a (t i)) x

def pivot (a : Fin n → F) (x y : Fin k → F) (j : Fin d) (t : Fin d → Fin n) : Prop :=
  let u := view a x t
  let v := view a y t
  (u j ≠ 0 ∨ v j ≠ 0) ∧ ∀ i, u j * v i = u i * v j

def singular (a : Fin n → F) (x y : Fin k → F) (t : Fin d → Fin n) :=
  ¬ wide (view a x t) (view a y t) ∧ ¬ flat (view a x t) (view a y t)

theorem has_pivot {a : Fin n → F} {x y : Fin k → F} {t : Fin d → Fin n}
    (h : singular a x y t) : ∃ j ∈ univ, pivot a x y j t := by
  have hi : ∃ j, view a x t j ≠ 0 ∨ view a y t j ≠ 0 := by
    by_contra! he
    exact h.2 ⟨funext fun i => (he i).1, funext fun i => (he i).2⟩
  obtain ⟨j,hj⟩ := hi
  exact ⟨j,mem_univ _,hj,fun i => by_contra fun hm => h.1 ⟨j,i,hm⟩⟩

theorem others (j : Fin d) : Fintype.card {i : Fin d // i ≠ j} = d - 1 := by
  rw [Fintype.card_subtype_compl (fun i => i = j), Fintype.card_fin]
  simp

variable [NeZero n]

omit [NeZero n] in
theorem vanish_many {I : Type} [Fintype I] [DecidableEq I] (a : Fin n → F) (ha : Function.Injective a)
    (z : Fin k → F) (hz : z ≠ 0) (A : (I → Fin n) → Prop)
    (ev : ∀ t, A t → ∀ i, MotherRoot.row (a (t i)) z = 0) :
    prob A ≤ (((k-1:ℕ):ℚ)/n)^Fintype.card I := by
  let G := univ.filter fun i => MotherRoot.row (a i) z = 0
  let B := univ.filter A
  let f : ↥B → (I → G) := fun t i => ⟨t.val i,
    mem_filter.mpr ⟨mem_univ _,ev _ (mem_filter.mp t.property).2 i⟩⟩
  have hi : Function.Injective f := by
    intro u v h
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  have hc := Fintype.card_le_of_injective f hi
  rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_coe] at hc
  have hG : G.card ≤ k-1 := MotherRoot.zeros a ha z hz
  unfold prob
  rw [div_pow,Fintype.card_fun,Fintype.card_fin, Nat.cast_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast hc.trans (Nat.pow_le_pow_left hG _)

theorem at_pivot (a : Fin n → F) (ha : Function.Injective a)
    {x y : Fin k → F} (h : wide x y) (j : Fin d) :
    prob (pivot a x y j) ≤ (((k-1:ℕ):ℚ)/n)^(d-1) := by
  let e := Equiv.piSplitAt j (fun _ => Fin n)
  refine pointwise e (pivot a x y j) _ ?_
  intro r
  let u := MotherRoot.row (a r) x
  let v := MotherRoot.row (a r) y
  have hp (t : {i : Fin d // i ≠ j} → Fin n) (he : pivot a x y j (e.symm (r,t))) :
      (u ≠ 0 ∨ v ≠ 0) ∧ ∀ i, u * MotherRoot.row (a (t i)) y = MotherRoot.row (a (t i)) x * v := by
    have eq := e.apply_symm_apply (r,t)
    have hj : (e.symm (r,t)) j = r := congrArg Prod.fst eq
    have hi (i : {i : Fin d // i ≠ j}) : (e.symm (r,t)) i.val = t i :=
      congrFun (congrArg Prod.snd eq) i
    refine ⟨?_,fun i => ?_⟩
    · simpa only [view,hj] using he.1
    · simpa only [view,hj,hi i] using he.2 i.val
  by_cases hn : u ≠ 0 ∨ v ≠ 0
  · rw [← others j]
    refine vanish_many (I:={i : Fin d // i ≠ j}) a ha _ (vanish h hn) _ ?_
    intro t he i
    have row (s : F) (z : Fin k → F) (r : F) :
        MotherRoot.row r (s • z) = s * MotherRoot.row r z := by
      simp only [MotherRoot.row, Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [MotherRoot.row_sub,row,row,(hp t he).2 i,mul_comm,sub_self]
  · have empty : (fun t => pivot a x y j (e.symm (r,t))) = fun _ => False := by
      funext t
      exact propext ⟨fun hh => hn (hp t hh).1,False.elim⟩
    rw [empty]
    simp only [prob,filter_false,card_empty,Nat.cast_zero,zero_div]
    positivity

theorem bad_basis (a : Fin n → F) (ha : Function.Injective a)
    {x y : Fin k → F} (h : wide x y) (d : ℕ) :
    prob (fun t : Fin d → Fin n => singular a x y t) ≤ d * (((k-1:ℕ):ℚ)/n)^(d-1) := by
  simpa only [card_univ,Fintype.card_fin] using
    V16Races.family (univ : Finset (Fin d)) (singular a x y) (pivot a x y)
      _ (fun _ z => has_pivot z) (fun j _ => at_pivot a ha h j)

end CST2.V17Row
