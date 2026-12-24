import JointPermutation

/-!
A uniform read of a fresh coordinate. The read may be an arbitrary projection
of a larger seed. Nonobserved bits are retained in the sample space. A single
uniform law can be shared among several predictions of one answer.
-/
open Finset
open scoped Classical
noncomputable section
namespace RationalSwitch.Joint

variable {X Y D Z I : Type}

/-- The condition says that no membership constraint in the current cell
uses the unread coordinate. It is enough for a common raw-table fork. -/
theorem freshFlat [Fintype D] {s : Finset X} (hs : s.Nonempty) (view : X ≃ D × Z)
    (fresh : ∀ x ∈ s, ∀ d : D, view.symm (d, (view x).2) ∈ s) :
    Flat s (fun x => (view x).1) univ := by
  refine flat_of_symmetric hs (fun _ _ => mem_univ _) ?_
  intro i _ j _
  apply card_le_card_of_injOn (fun x => view.symm (j, (view x).2))
  · intro x hx
    exact mem_filter.mpr ⟨fresh x (mem_filter.mp hx).1 j, by simp⟩
  · intro x hx y hy eq
    apply view.injective
    exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
      (Prod.mk.inj (view.symm.injective eq)).2

/-- Cache-free common draws and unreachable forward queries are compared
without any deletion. They can still be booked in an upper-bound ledger. -/
theorem commonFork [Fintype D] {s : Finset X} {u : Finset Y} {a : X → D} {b : Y → D}
    {L : X → ℚ} {S cost : Y → ℚ} {allowed : Finset D}
    (trueLaw : Flat s a allowed) (simLaw : Flat u b allowed)
    (budget : ∀ y ∈ u, 0 ≤ cost y)
    (branches : ∀ d, (fibre s a d).Nonempty → (fibre u b d).Nonempty →
      Coupled L S (fibre s a d) (fibre u b d) cost) : Coupled L S s u cost := by
  refine .fork a b ∅ 0 (by simp) (fun d _ => ?_) budget ?_
  · rw [trueLaw, simLaw]
  · simpa only [sub_zero] using (fun d (_ : d ∉ (∅ : Finset D)) => branches d)

structure Source (X D : Type) [Fintype X] [Fintype D] where
  read : X → D
  flat : Flat univ read univ

namespace Source
variable [Fintype X] [Fintype D] [Nonempty X]

/-- A coordinate split proves flatness without enumerating the domain. -/
def ofSplit (view : X ≃ D × Z) : Source X D :=
  ⟨fun x => (view x).1, freshFlat univ_nonempty view (fun _ _ _ => mem_univ _)⟩

theorem hit (r : Source X D) (targets : Finset D) (loss : X → ℚ) {price budget : ℚ}
    (small : (targets.card : ℚ) ≤ budget) (hp : 0 ≤ price)
    (dom : ∀ a, loss a ≤ if r.read a ∈ targets then price else 0) :
    (∑ a, loss a) ≤ ∑ _ : X, price * budget / (Fintype.card D : ℚ) := by
  have hx : (0 : ℚ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have mass (i : D) : ((fibre univ r.read i).card : ℚ) =
      (1 / (Fintype.card D : ℚ)) * Fintype.card X := by
    have h := r.flat i
    rw [ite_eq_left (mem_univ _), wt, card_univ, card_univ] at h
    exact (div_eq_iff hx.ne').mp h
  have coin (x : X) :
      (if r.read x ∈ targets then price else 0) =
        ∑ i ∈ targets, if r.read x = i then price else 0 := by simp
  refine (sum_le_sum fun x _ => (dom x).trans_eq (coin x)).trans ?_
  rw [sum_comm]
  unfold fibre at mass
  simp only [← sum_filter, sum_const, nsmul_eq_mul, mass, card_univ]
  apply le_trans (mul_le_mul_of_nonneg_right small
    (mul_nonneg (mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) hx.le) hp))
  exact le_of_eq (by simp only [div_eq_mul_inv, mul_one, mul_comm, mul_assoc, mul_left_comm])

end Source
end RationalSwitch.Joint
