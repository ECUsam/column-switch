import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-! Isolating coordinates on a finite set by diagonal multiplication. -/

open Module Finset
open scoped Classical
noncomputable section
namespace CST2.Isolated

variable {E P : Type} [Field E] {W : Submodule E (P → E)} {s : Finset P} {r f : P → E}

/-- A coordinate is isolated if some vector is supported there on the restriction to s.
The vector may have arbitrary values off s. -/
def isolated (W : Submodule E (P → E)) (s : Finset P) (x : P) : Prop :=
  ∃ f ∈ W, f x ≠ 0 ∧ ∀ y ∈ s, y ≠ x → f y = 0

/-- The isolation witnesses are independent by evaluation at their own coordinates. -/
theorem card_le [Fintype P] (W : Submodule E (P → E)) (s : Finset P) :
    (s.filter (isolated W s)).card ≤ finrank E W := by
  let t := s.filter (isolated W s)
  have ex (i : ↥t) : ∃ v : W, (v : P → E) i.val ≠ 0 ∧
      ∀ y ∈ s, y ≠ i.val → (v : P → E) y = 0 := by
    obtain ⟨f, hf, hn, hz⟩ := (mem_filter.mp i.property).2
    exact ⟨⟨f, hf⟩, hn, hz⟩
  choose v hn hz using ex
  have independent : LinearIndependent E v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    let ev : W →ₗ[E] E := (LinearMap.proj i.val).comp W.subtype
    have he := congrArg ev hc
    rw [map_sum, map_zero, sum_eq_single i] at he
    · rw [map_smul, smul_eq_mul] at he
      exact (mul_eq_zero.mp he).resolve_right (hn i)
    · intro j _ hji
      have hne : i.val ≠ j.val := fun h => hji (Subtype.ext h.symm)
      have hzj : ev (v j) = 0 := hz j i.val (mem_filter.mp i.property).1 hne
      rw [map_smul, hzj, smul_zero]
    · exact fun h => (h (mem_univ i)).elim
  exact (Fintype.card_coe t) ▸ independent.fintype_card_le_finrank

/-- If multiplication by an injective diagonal preserves the restricted space,
subtracting r(y) times the old vector kills y while preserving the value at x
up to a nonzero factor. Iterate over all coordinates other than x. -/
theorem of_closed (hr : Function.Injective r)
    (h : ∀ f ∈ W, ∃ g ∈ W, ∀ x ∈ s, g x = r x * f x)
    {x : P} (hx : x ∈ s) (hf : f ∈ W) (hne : f x ≠ 0) : isolated W s x := by
  have aux (u : Finset P) (hu : u ⊆ s) : isolated W u x := by
    induction u using Finset.induction_on with
    | empty => exact ⟨f, hf, hne, by simp⟩
    | @insert y u _ ih =>
      obtain ⟨v, hv, hn, hz⟩ := ih (fun _ ha => hu (mem_insert_of_mem ha))
      by_cases hy : y = x
      · refine ⟨v, hv, hn, ?_⟩
        intro z hzu hzx
        exact hz z ((mem_insert.mp hzu).resolve_left (fun hzy => hzx (hzy.trans hy))) hzx
      obtain ⟨g, hg, he⟩ := h v hv
      refine ⟨g - r y • v, W.sub_mem hg (W.smul_mem _ hv), ?_, ?_⟩
      · change g x - r y * v x ≠ 0
        rw [he x hx, ← sub_mul]
        exact mul_ne_zero (sub_ne_zero.mpr (hr.ne (Ne.symm hy))) hn
      · intro z hzu hzx
        change g z - r y * v z = 0
        rw [he z (hu hzu)]
        rcases mem_insert.mp hzu with rfl | hzu'
        · exact sub_self _
        · rw [hz z hzu' hzx, mul_zero, mul_zero, sub_self]
  exact aux s (Subset.refl s)

end CST2.Isolated
#print axioms CST2.Isolated.card_le
#print axioms CST2.Isolated.of_closed

