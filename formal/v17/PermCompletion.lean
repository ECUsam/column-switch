import OnlineCells
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Exact forward law of the uniform completion of a partial graph. We
state the result with cardinalities multiplied through, so it also
covers a graph with no permutation extensions. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.PermCompletion
open OnlineCells
set_option maxHeartbeats 1800000

variable {A : Type} [Fintype A] [DecidableEq A]

def pool (G : Finset (A × A)) : Finset (Equiv.Perm A) :=
  univ.filter fun π => ∀ e ∈ G, π e.1 = e.2

variable {G : Finset (A × A)} {x y z : A}

theorem mem_pool {π : Equiv.Perm A} :
    π ∈ pool G ↔ ∀ e ∈ G, π e.1 = e.2 := by
  simp only [pool,mem_filter,mem_univ,true_and]

theorem free (hx : x ∉ G.image Prod.fst) {π : Equiv.Perm A} (hp : π ∈ pool G) :
    π x ∈ univ \ G.image Prod.snd := by
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro h
  obtain ⟨e,he,eq⟩ := mem_image.mp h
  exact hx (mem_image.mpr ⟨e,he,π.injective ((mem_pool.mp hp e he).trans eq)⟩)

theorem swap_le (hy : y ∈ univ \ G.image Prod.snd)
    (hz : z ∈ univ \ G.image Prod.snd) (x : A) :
    ((pool G).filter fun π => π x = y).card ≤ ((pool G).filter fun π => π x = z).card := by
  apply card_le_card_of_injOn (fun π : Equiv.Perm A => π.trans (Equiv.swap y z))
  · intro π hp
    obtain ⟨h,eq⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨mem_pool.mpr ?_,?_⟩
    · intro e he
      have hem : e.2 ∈ G.image Prod.snd := mem_image_of_mem _ he
      rw [Equiv.trans_apply,mem_pool.mp h e he]
      exact Equiv.swap_apply_of_ne_of_ne
        (ne_of_mem_of_not_mem hem (mem_sdiff.mp hy).2)
        (ne_of_mem_of_not_mem hem (mem_sdiff.mp hz).2)
    · rw [Equiv.trans_apply,eq,Equiv.swap_apply_left]
  · intro π _ ρ _ eq
    apply Equiv.ext
    intro a
    exact (Equiv.swap y z).injective (congrArg (fun q : Equiv.Perm A => q a) eq)

theorem mass (hx : x ∉ G.image Prod.fst) (hy : y ∈ univ \ G.image Prod.snd) :
    (pool G).card = (univ \ G.image Prod.snd).card *
      ((pool G).filter fun π => π x = y).card := by
  have maps : (↑(pool G) : Set (Equiv.Perm A)).MapsTo (fun π => π x)
      (↑(univ \ G.image Prod.snd) : Set A) := fun _ hp => free hx hp
  rw [card_eq_sum_card_fiberwise maps]
  calc
    _ = ∑ _z ∈ univ \ G.image Prod.snd, ((pool G).filter fun π => π x = y).card :=
      sum_congr rfl fun z hz => le_antisymm (swap_le hz hy x) (swap_le hy hz x)
    _ = _ := by simp only [sum_const,nsmul_eq_mul,Nat.cast_id]

theorem forward (hx : x ∉ G.image Prod.fst) (y : A) :
    ((child (pool G) (fun π => π x) y).card : ℚ) = (pool G).card *
      (if y ∈ univ \ G.image Prod.snd then 1 / (((univ \ G.image Prod.snd).card : ℕ) : ℚ)
       else 0) := by
  have cv : child (pool G) (fun π => π x) y = (pool G).filter fun π => π x = y := by
    ext π
    simp only [child,mem_filter]
  rw [cv]
  by_cases hy : y ∈ univ \ G.image Prod.snd
  · have pos : (0 : ℚ) < (univ \ G.image Prod.snd).card :=
      Nat.cast_pos.mpr (card_pos.mpr ⟨y,hy⟩)
    rw [ite_eq_left hy,← mul_div_assoc,mul_one,eq_div_iff pos.ne',mass hx hy,Nat.cast_mul,mul_comm]
  · have hz : ((pool G).filter fun π => π x = y) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro π hp
      obtain ⟨h,eq⟩ := mem_filter.mp hp
      exact hy (eq ▸ free hx h)
    rw [ite_eq_right hy,hz,card_empty,Nat.cast_zero,mul_zero]

end CST2.PermCompletion
#print axioms CST2.PermCompletion.mem_pool
#print axioms CST2.PermCompletion.free
#print axioms CST2.PermCompletion.swap_le
#print axioms CST2.PermCompletion.mass
#print axioms CST2.PermCompletion.forward
