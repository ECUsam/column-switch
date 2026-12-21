import ExposureScalar

/-! For rank sum one all but one input block vanish. Both possible
tensor factors on the active branch are nonzero, so all outputs in
a row vanish together. This gives the one-mask case of (15). -/
open Finset Module
open scoped Classical
noncomputable section
namespace CST2.ExposureOne
open Tensor TensorGate TensorImage ExposureOrder
set_option maxHeartbeats 2500000
set_option maxRecDepth 6400

variable {F : Type} [Field F] {n : ℕ}

theorem sparse (odd : (2:F) ≠ 0) (x : Word Bool n → F) (i : Word Bool n)
    (only : ∀ j, j ≠ i → x j = 0) (a : Word Bool n) :
    encode x a = 0 ↔ x i = 0 := by
  induction n with
  | zero =>
    change Unit at i a
    cases i
    cases a
    rfl
  | succ n ih =>
    obtain ⟨b,i⟩ := i
    obtain ⟨d,a⟩ := a
    have child_zero : ∀ j, j ≠ i → child x d j = 0 := by
      intro j hj
      have f := only (false,j) (fun e => hj (congrArg Prod.snd e))
      have g := only (true,j) (fun e => hj (congrArg Prod.snd e))
      simp [child,gate,f,g]
    change encode (child x d) a = 0 ↔ _
    rw [ih _ i child_zero]
    cases b with
    | false =>
      have h := only (true,i) (fun e => (by decide : true ≠ false) (congrArg Prod.fst e))
      simp [child,gate,h]
    | true =>
      have h := only (false,i) (fun e => (by decide : false ≠ true) (congrArg Prod.fst e))
      cases d <;> simp [child,gate,h,← two_mul,odd]

variable (U : Word Bool n → Submodule F F)

theorem one_active (dim : ∑ i, finrank F (U i) = 1) :
    ∃ i, ∀ j, j ≠ i → U j = ⊥ := by
  have pos : ∃ i, 0 < finrank F (U i) := by
    by_contra! h
    have he : ∀ i, finrank F (U i) = 0 := fun i => Nat.eq_zero_of_le_zero (h i)
    simp [he] at dim
  obtain ⟨i,hi⟩ := pos
  refine ⟨i,fun j hj => ?_⟩
  rw [← add_sum_erase _ _ (mem_univ i)] at dim
  have le : finrank F (U j) ≤ ∑ a ∈ univ.erase i, finrank F (U a) :=
    single_le_sum (fun a _ => Nat.zero_le (finrank F (U a))) (mem_erase.mpr ⟨hj,mem_univ _⟩)
  exact Submodule.finrank_eq_zero.mp (by omega)

variable {J : Type} (x : J → Word Bool n → F)

theorem together (odd : (2:F) ≠ 0) (dim : ∑ i, finrank F (U i) = 1)
    (mem : ∀ j i, x j i ∈ U i) (j : J) (a b : Word Bool n) :
    encode (x j) a = 0 ↔ encode (x j) b = 0 := by
  obtain ⟨i,hi⟩ := one_active U dim
  have h : ∀ k, k ≠ i → x j k = 0 := by
    intro k hk
    have hm := mem j k
    rwa [hi k hk,Submodule.mem_bot] at hm
  exact (sparse odd _ i h a).trans (sparse odd _ i h b).symm

variable [DecidableEq F] [Fintype J] {Z : ℕ}

theorem fixed (odd : (2:F) ≠ 0) (dim : ∑ i, finrank F (U i) = 1)
    (mem : ∀ j i, x j i ∈ U i)
    (bad : Z < ExposureScalar.zeros (fun a : J × Word Bool n => encode (x a.1) a.2))
    (s : Word Bool n) :
    target 1 n Z (∑ i, finrank F (U i)) ≤
      cost U ExposureRule.scalar (fun a : J × Word Bool n => encode (x a.1) a.2) s :=
  ExposureScalar.one U _ bad (together U x odd dim mem) s

end CST2.ExposureOne
#print axioms CST2.ExposureOne.sparse
#print axioms CST2.ExposureOne.one_active
#print axioms CST2.ExposureOne.together
#print axioms CST2.ExposureOne.fixed
