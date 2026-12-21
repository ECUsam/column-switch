import CodeProject

/-! Relate the actual list of array messages to the scalar functional
bound used by the head projection. Restriction to a partial transcript
only needs an embedding into the public rows. No ordering, independence
or precommitment of the selected rows is required. -/
open Module Finset
open scoped Classical
noncomputable section
namespace CST2.CodeBridge
open CodeProject
set_option maxHeartbeats 1500000

variable {A I J F : Type} [Fintype I] [Fintype J] [Field F] [Fintype F]
  {D : I → J → F} {T L : ℕ}

omit [Fintype F] in
theorem supports (y : I → F) (x : J → F) :
    supp D y (asMap F J F x) = hits D (fun _ => True) y x := by
  ext i
  rw [mem_supp,mem_hits,asMap_eval,true_and]
  rfl

theorem count (D : I → J → F) (T : ℕ) (y : I → F) :
    ((maps F (J → F) F).filter (fun x => T ≤ (supp D y x).card)).card =
      (candidates D (fun _ => True) y T).card := by
  have eq : (maps F (J → F) F).filter (fun x => T ≤ (supp D y x).card) =
      (candidates D (fun _ => True) y T).image (asMap F J F) := by
    ext z
    obtain ⟨x,rfl⟩ := (asMap F J F).surjective z
    rw [mem_filter,supports,and_iff_right (mem_maps _),← mem_candidates]
    constructor
    · exact mem_image_of_mem _
    · intro h
      obtain ⟨w,hw,he⟩ := mem_image.mp h
      exact ((asMap F J F).injective he) ▸ hw
  rw [eq,card_image_of_injective _ (asMap F J F).injective]

theorem list_tight (h : scalarList D T L) : ListBound F D T (L-1) := by
  intro y
  rw [count]
  exact Nat.le_pred_of_lt (h y)

theorem list_bound (h : scalarList D T L) : ListBound F D T L := by
  intro y
  rw [count]
  exact (h y).le

theorem strict_iff : scalarList D T (L+1) ↔ ListBound F D T L := by
  constructor
  · exact list_tight
  · intro h y
    have hy := h y
    rw [count] at hy
    exact Nat.lt_succ_of_le hy

variable [Fintype A] {D' : A → J → F}

theorem restrict (h : ListBound F D T L) (e : A ↪ I) : ListBound F (D ∘ e) T L := by
  intro y
  let full := Function.extend e y (0 : I → F)
  refine le_trans (card_le_card ?_) (h full)
  intro x hx
  refine mem_filter.mpr ⟨mem_maps _,(mem_filter.mp hx).2.trans ?_⟩
  have sub : (supp (D ∘ e) y x).map e ⊆ supp D full x := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
    apply mem_supp.mpr
    exact (mem_supp.mp hi).trans (e.injective.extend_apply y 0 i).symm
  simpa only [card_map] using card_le_card sub

theorem on_rows (h : scalarList D T L) (e : A ↪ I) : ListBound F (D ∘ e) T L :=
  restrict (list_bound h) e

theorem on_table (h : scalarList D T L) (e : A ↪ I) (he : ∀ i, D' i = D (e i)) :
    ListBound F D' T L := by
  have eq : D' = D ∘ e := funext he
  rw [eq]
  exact on_rows h e

end CST2.CodeBridge
#print axioms CST2.CodeBridge.supports
#print axioms CST2.CodeBridge.count
#print axioms CST2.CodeBridge.list_tight
#print axioms CST2.CodeBridge.list_bound
#print axioms CST2.CodeBridge.strict_iff
#print axioms CST2.CodeBridge.restrict
#print axioms CST2.CodeBridge.on_rows
#print axioms CST2.CodeBridge.on_table
