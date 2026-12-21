import V17PathDefs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Sum over every choice of centers while following a fixed sequence
of distinct row addresses. The state can use all previous centers and
row values. A transposition with a spare row isolates the next read. -/
open Finset Function
open scoped Classical
noncomputable section
namespace CST2.V17Path
set_option maxHeartbeats 1500000

variable {n m : ℕ} {S B Y : Type}

def swap (i : Fin n) : Equiv.Perm (B × (Fin n → B)) where
  toFun x := (x.2 i, update x.2 i x.1)
  invFun x := (x.2 i, update x.2 i x.1)
  left_inv x := by simp
  right_inv x := by simp

theorem expose [Fintype B] (i : Fin n) (G : B → (Fin n → B) → ℝ)
    (ok : ∀ b w a, G b (update w i a) = G b w) :
    ∑ b, ∑ w, G b w = (Fintype.card B : ℝ) * ∑ w, G (w i) w := by
  have h := Equiv.sum_comp (swap (B:=B) i) (fun x => G x.1 x.2)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simp only [swap,Equiv.coe_fn_mk,ok,sum_const,card_univ,nsmul_eq_mul] at h
  exact h.symm

variable (next : S → Fin n → Fin m → B → Y → S)
    (Z : S → Fin n → Fin m → B → Y → ℝ)
    [Fintype Y]

def mass (w : Fin n → B) : S → List (Step n m) → ℝ
  | _, [] => 1
  | s, a :: l => ∑ y, Z s a.1 a.2 (w a.1) y *
      mass w (next s a.1 a.2 (w a.1) y) l

theorem unchanged (w : Fin n → B) (s : S) (l : List (Step n m))
    (i : Fin n) (b : B) (h : i ∉ l.map Prod.fst) :
    mass next Z (update w i b) s l = mass next Z w s l := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at h
    simp only [mass,update_of_ne (Ne.symm h.1),ih _ h.2]

variable (hz : ∀ s i j b y, 0 ≤ Z s i j b y)
include hz

theorem positive_mass (w : Fin n → B) (s : S) (l : List (Step n m)) :
    0 ≤ mass next Z w s l := by
  induction l generalizing s with
  | nil => exact zero_le_one
  | cons a l ih => exact sum_nonneg fun _ _ => mul_nonneg (hz ..) (ih _)

theorem dominates (w : Fin n → B) (s : S) (l : List (Step n m)) (y : Fin n → Y) :
    product next Z w y s l ≤ mass next Z w s l := by
  induction l generalizing s with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [product_cons, mass]
    refine le_trans ?_ (single_le_sum (f:=fun v => Z s a.1 a.2 (w a.1) v *
        mass next Z w (next s a.1 a.2 (w a.1) v) l)
      (fun _ _ => mul_nonneg (hz ..) (positive_mass next Z hz ..)) (mem_univ (y a.1)))
    exact mul_le_mul_of_nonneg_left (ih _) (hz ..)

variable [Fintype B] [Nonempty B] {c : ℝ}
    (row : ∀ s i j, ∑ b, ∑ y, Z s i j b y ≤ c * Fintype.card B)
include row

theorem expectation (s : S) (l : List (Step n m)) (hn : (l.map Prod.fst).Nodup) :
    ∑ w, mass next Z w s l ≤ c^l.length * Fintype.card (Fin n → B) := by
  induction l generalizing s with
  | nil => simp [mass]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hn
    have hb : (0:ℝ) < Fintype.card B := Nat.cast_pos.mpr Fintype.card_pos
    let G := fun b (w : Fin n → B) => ∑ y, Z s a.1 a.2 b y *
      mass next Z w (next s a.1 a.2 b y) l
    have active : ∀ b w u, G b (update w a.1 u) = G b w := by
      intro b w u
      exact sum_congr rfl fun _ _ => congrArg (_ * ·) (unchanged next Z w _ l a.1 u ha)
    let T := c^l.length * Fintype.card (Fin n → B)
    have ht : 0 ≤ T := le_trans (sum_nonneg fun _ _ => positive_mass next Z hz ..) (ih s hl)
    apply le_of_mul_le_mul_left _ hb
    change Fintype.card B * ∑ w, G (w a.1) w ≤ _
    rw [← expose _ G active]
    calc
      _ ≤ ∑ b, (∑ y, Z s a.1 a.2 b y) * T := by
        apply sum_le_sum
        intro b _
        unfold G
        rw [sum_comm, sum_mul]
        apply sum_le_sum
        intro y _
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (ih _ hl) (hz ..)
      _ = (∑ b, ∑ y, Z s a.1 a.2 b y) * T := (sum_mul ..).symm
      _ ≤ (c * Fintype.card B) * T := mul_le_mul_of_nonneg_right (row ..) ht
      _ = _ := by
        unfold T
        rw [List.length_cons,pow_succ]
        ac_rfl

end CST2.V17Path
