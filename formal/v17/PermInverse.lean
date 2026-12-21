import PermCompletion

/-! Appendix B.4. Reverse the partial graph and each of its completions.
The same bijection restricts to the queried child, even if the original
graph has no completion. -/
open Finset
noncomputable section
namespace CST2.PermInverse
open OnlineCells PermCompletion

variable {A : Type} [DecidableEq A]

def flip (G : Finset (A × A)) : Finset (A × A) := G.image Prod.swap

theorem first (G : Finset (A × A)) :
    (flip G).image Prod.fst = G.image Prod.snd := by
  rw [flip,image_image]
  rfl

theorem second (G : Finset (A × A)) :
    (flip G).image Prod.snd = G.image Prod.fst := by
  rw [flip,image_image]
  rfl

def reversePerm (A : Type) : Equiv.Perm A ≃ Equiv.Perm A where
  toFun π := π.symm
  invFun π := π.symm
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype A]

theorem reverse_mem (G : Finset (A × A)) (π : Equiv.Perm A) :
    π ∈ pool G ↔ π.symm ∈ pool (flip G) := by
  rw [pool,pool,mem_filter,mem_filter]
  constructor
  · intro h
    refine ⟨mem_univ _,?_⟩
    intro e he
    obtain ⟨f,hf,rfl⟩ := mem_image.mp he
    change π.symm f.2 = f.1
    rw [← h.2 f hf,π.symm_apply_apply]
  · intro h
    refine ⟨mem_univ _,?_⟩
    intro f hf
    have hu := h.2 (Prod.swap f) (mem_image_of_mem _ hf)
    change π.symm f.2 = f.1 at hu
    rw [← hu,π.apply_symm_apply]

theorem pool_card (G : Finset (A × A)) :
    (pool G).card = (pool (flip G)).card :=
  card_equiv (reversePerm A) (reverse_mem G)

theorem child_card (G : Finset (A × A)) (y x : A) :
    (child (pool G) (fun π => π.symm y) x).card =
      (child (pool (flip G)) (fun π => π y) x).card := by
  apply card_equiv (reversePerm A)
  intro π
  simp only [child,mem_filter]
  exact and_congr (reverse_mem G π) Iff.rfl

theorem inverse {G : Finset (A × A)} {y : A} (hy : y ∉ G.image Prod.snd) (x : A) :
    ((child (pool G) (fun π => π.symm y) x).card : ℚ) =
      (pool G).card * (if x ∈ univ \ G.image Prod.fst
       then 1 / (((univ \ G.image Prod.fst).card : ℕ) : ℚ) else 0) := by
  have hf : y ∉ (flip G).image Prod.fst := by rw [first]; exact hy
  rw [child_card,pool_card,forward hf x,second]

end CST2.PermInverse
#print axioms CST2.PermInverse.first
#print axioms CST2.PermInverse.second
#print axioms CST2.PermInverse.reverse_mem
#print axioms CST2.PermInverse.pool_card
#print axioms CST2.PermInverse.child_card
#print axioms CST2.PermInverse.inverse
