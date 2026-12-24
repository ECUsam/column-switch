import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.Ring

/-! The tensor weights in Lemma 4.2, indexed in high-bit-first order.
Counts are over all field inputs, not just Boolean points. -/
namespace CST2.Tensor
open Finset
open scoped Classical
noncomputable section

/-- Fixed-length words. The first projection is the high coordinate. -/
def Word (A : Type) : ℕ → Type
  | 0 => Unit
  | n+1 => A × Word A n

instance wordFintype {A : Type} [Fintype A] : (n : ℕ) → Fintype (Word A n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => by
    letI : Fintype (Word A n) := wordFintype n
    exact inferInstanceAs (Fintype (A × Word A n))

theorem word_card {A : Type} [Fintype A] (n : ℕ) :
    Fintype.card (Word A n) = Fintype.card A ^ n := by
  induction n with
  | zero => exact Fintype.card_unit.trans (pow_zero _).symm
  | succ n ih =>
    change Fintype.card (A × Word A n) = _
    rw [Fintype.card_prod, ih, pow_succ']

variable {E : Type} [Field E]

def chi : (n : ℕ) → Word E n → Word Bool n → E
  | 0 => fun _ _ => 1
  | n+1 => fun (t : E × Word E n) (i : Bool × Word Bool n) =>
    (if i.1 then t.1 else 1 - t.1) * chi n t.2 i.2

def value (n : ℕ) (w : Word Bool n → E) (t : Word E n) : E :=
  ∑ i, chi n t i * w i

theorem value_step (n : ℕ) (w : Word Bool (n+1) → E) (s : E) (t : Word E n) :
    value (n+1) w (s,t) = s * value n (fun i => w (true,i)) t +
      (1 - s) * value n (fun i => w (false,i)) t := by
  unfold value
  change (∑ i : Bool × Word Bool n, chi (n+1) (s,t) i * w i) = _
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [chi, ite_true, Bool.false_eq_true, ite_false, mul_assoc, mul_sum]

/-- A conditional bound outside a bad set of suffixes. -/
theorem fibres {U V : Type} [Fintype U] [Fintype V] (p : U → V → Prop)
    (q : V → Prop) (Q a b : ℕ) [DecidablePred q]
    (hq : Q * (univ.filter q).card ≤ b * Fintype.card V)
    (hp : ∀ v, ¬ q v →
      Q * (univ.filter (fun u => p u v)).card ≤ a * Fintype.card U) :
    Q * (univ.filter (fun z : U × V => p z.1 z.2)).card ≤
      (a + b) * Fintype.card (U × V) := by
  have split : (univ.filter (fun z : U × V => p z.1 z.2)).card =
      ∑ v, (univ.filter (fun u => p u v)).card := by
    simp only [card_filter, Fintype.sum_prod_type_right]
  rw [split, mul_sum]
  calc
    _ ≤ ∑ v, (a * Fintype.card U + (if q v then 1 else 0) * (Q * Fintype.card U)) := by
      apply sum_le_sum
      intro v _
      by_cases h : q v
      · simp only [h, ite_true, one_mul]
        refine le_trans ?_ (Nat.le_add_left _ _)
        apply Nat.mul_le_mul_left
        exact (card_filter_le _ _).trans_eq card_univ
      · simp only [h, ite_false, zero_mul, add_zero]
        exact hp v h
    _ = Fintype.card V * (a * Fintype.card U) +
        (Q * (univ.filter q).card) * Fintype.card U := by
      rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, ← sum_mul, card_filter q]
      ring
    _ ≤ Fintype.card V * (a * Fintype.card U) +
        (b * Fintype.card V) * Fintype.card U :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ hq) _
    _ = _ := by rw [Fintype.card_prod]; ring

theorem affine_one [Fintype E] {x y : E} (h : ¬ (x = 0 ∧ y = 0)) :
    (univ.filter (fun s : E => s * x + (1 - s) * y = 0)).card ≤ 1 := by
  apply card_le_one.mpr
  intro s hs t ht
  have h₁ := (mem_filter.mp hs).2
  have h₂ := (mem_filter.mp ht).2
  have hh : (s-t)*(x-y) = 0 := by
    calc
      _ = (s*x+(1-s)*y) - (t*x+(1-t)*y) := by ring
      _ = 0 := by rw [h₁,h₂,sub_self]
  rcases mul_eq_zero.mp hh with he|he
  · exact sub_eq_zero.mp he
  · have hxy := sub_eq_zero.mp he
    have hy : y = 0 := by
      calc
        y = s*y+(1-s)*y := by ring
        _ = 0 := by rw [hxy] at h₁; exact h₁
    exact (h ⟨hxy.trans hy,hy⟩).elim

variable [Fintype E]

theorem value_zero_count (b : ℕ) (w : Word Bool b → E) (hw : w ≠ 0) :
    Fintype.card E * (univ.filter (fun t : Word E b => value b w t = 0)).card ≤
      b * Fintype.card (Word E b) := by
  induction b with
  | zero =>
    have hn : w () ≠ 0 := by
      intro h
      apply hw
      funext i
      cases i
      exact h
    change Fintype.card E *
      (univ.filter (fun t : Unit => (∑ i : Unit, chi 0 t i * w i) = 0)).card ≤ _
    have he (t : Unit) : (∑ i : Unit, chi 0 t i * w i) = w () := by
      rw [show (univ : Finset Unit) = {()} by decide, sum_singleton]
      simp [chi]
    simp only [he]
    simp [hn]
  | succ b ih =>
    let x := fun i : Word Bool b => w (true,i)
    let y := fun i : Word Bool b => w (false,i)
    have parts : x ≠ 0 ∨ y ≠ 0 := by
      by_contra! h
      apply hw
      funext ⟨i,j⟩
      cases i
      · exact congrFun h.2 j
      · exact congrFun h.1 j
    let q := fun t => value b x t = 0 ∧ value b y t = 0
    have hq : Fintype.card E * (univ.filter q).card ≤ b * Fintype.card (Word E b) := by
      rcases parts with hx|hy
      · refine (Nat.mul_le_mul_left _ (card_le_card ?_)).trans (ih x hx)
        intro t ht
        exact mem_filter.mpr ⟨mem_univ t, (mem_filter.mp ht).2.1⟩
      · refine (Nat.mul_le_mul_left _ (card_le_card ?_)).trans (ih y hy)
        intro t ht
        exact mem_filter.mpr ⟨mem_univ t, (mem_filter.mp ht).2.2⟩
    conv_rhs =>
      lhs
      rw [Nat.add_comm b 1]
    apply fibres (fun s t => value (b+1) w (s,t) = 0) q (Fintype.card E) 1 b hq
    intro t ht
    simp only [value_step,one_mul]
    simpa only [mul_one] using
      Nat.mul_le_mul_left (Fintype.card E)
        (affine_one (x := value b x t) (y := value b y t) ht)

/-- Zero count for a nonzero tensor of coefficients. -/
theorem zero_count (b : ℕ) (w : Word Bool b → E) (hw : w ≠ 0) :
    Fintype.card E * (univ.filter (fun t : Word E b => ∑ i, chi b t i * w i = 0)).card ≤
      b * Fintype.card (Word E b) := value_zero_count b w hw

/-- Tensor evaluation of a matrix with independent row and column points. -/
def parent (a b : ℕ) (X : Word Bool a → Word Bool b → E)
    (z : Word E a × Word E b) : E :=
  value a (fun i => value b (X i) z.2) z.1

theorem pair_bound (a b : ℕ) (X Y : Word Bool a → Word Bool b → E) (hne : X ≠ Y) :
    Fintype.card E * (univ.filter (fun z => parent a b X z = parent a b Y z)).card ≤
      (a+b) * Fintype.card (Word E a × Word E b) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  let q := fun t : Word E b => value b (X i - Y i) t = 0
  have hq := value_zero_count b (X i - Y i) (sub_ne_zero.mpr hi)
  apply fibres (fun s t => parent a b X (s,t) = parent a b Y (s,t))
    q (Fintype.card E) a b hq
  intro t ht
  let w := fun j => value b (X j - Y j) t
  have hw : w ≠ 0 := by
    intro he
    exact ht (congrFun he i)
  have he (s : Word E a) : value a w s = parent a b X (s,t) - parent a b Y (s,t) := by
    simp only [w, parent, value, Pi.sub_apply, mul_sub, sum_sub_distrib]
  simpa only [he, sub_eq_zero] using value_zero_count a w hw

end
end CST2.Tensor

#print axioms CST2.Tensor.word_card
#print axioms CST2.Tensor.value_step
#print axioms CST2.Tensor.fibres
#print axioms CST2.Tensor.affine_one
#print axioms CST2.Tensor.value_zero_count
#print axioms CST2.Tensor.zero_count
#print axioms CST2.Tensor.pair_bound
