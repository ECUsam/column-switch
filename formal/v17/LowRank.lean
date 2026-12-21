import RankGrowth

/-! An affine interpolation criterion for the first rank in Appendix A.1. -/
open Module Finset
namespace CST2.Growth

variable {E P : Type} [Field E] [Fintype P] {W : Submodule E (P → E)}
  {s u : Finset P} {r f : P → E}

/-- Keeping the restriction rank keeps the entire kernel of restriction. -/
theorem van_eq_of_rank (hu : u ⊆ s) (hrk : rk W s ≤ rk W u) : van W u = van W s := by
  symm
  apply Submodule.eq_of_le_of_finrank_le (van_anti W hu)
  have hw := Submodule.finrank_mono (van_le W u)
  unfold rk at hrk
  omega

/-- A coordinate that separates a function from zero strictly raises the rank. -/
theorem rk_strict (hu : u ⊆ s) (hf : f ∈ van W u) {x : P} (hx : x ∈ s)
    (hfx : f x ≠ 0) : rk W u < rk W s := by
  apply lt_of_not_ge
  intro h
  rw [van_eq_of_rank hu h] at hf
  exact hfx ((van_mem.mp hf).2 x hx)

/-- Two points with distinct coordinates already see both affine generators. -/
theorem rk_two (hr : Function.Injective r) (hone : (1 : P → E) ∈ W) (hc : r ∈ W)
    {x y : P} (hx : x ∈ s) (hy : y ∈ s) (hne : y ≠ x) : 2 ≤ rk W s := by
  have h₁ : rk W ∅ < rk W {x} :=
    rk_strict (empty_subset _) (van_mem.mpr ⟨hone, by simp⟩) (mem_singleton_self x)
      (by simp)
  have hf : r - r x • (1 : P → E) ∈ van W {x} :=
    van_mem.mpr ⟨W.sub_mem hc (W.smul_mem _ hone), by simp⟩
  have h₂ := rk_strict (singleton_subset_iff.mpr hx) hf hy
    (by simpa using sub_ne_zero.mpr (hr.ne hne) : (r - r x • (1 : P → E)) y ≠ 0)
  omega

/-- On a set of restriction rank at most two, all coordinates are affine in r.
The empty and singleton sets need no division. -/
theorem low_rank (hr : Function.Injective r) (hone : (1 : P → E) ∈ W) (hc : r ∈ W)
    (hd : rk W s ≤ 2) : ∀ f ∈ W, ∃ A B : E, ∀ x ∈ s, f x = A + B * r x := by
  classical
  intro f hf
  by_cases hs : s.Nonempty
  swap
  · exact ⟨0, 0, fun x hx => (hs ⟨x,hx⟩).elim⟩
  obtain ⟨x,hx⟩ := hs
  by_cases htwo : ∃ y ∈ s, y ≠ x
  swap
  · refine ⟨f x, 0, fun y hy => ?_⟩
    have he : y = x := by_contra fun h => htwo ⟨y,hy,h⟩
    simp [he]
  obtain ⟨y,hy,hne⟩ := htwo
  have hu : ({x,y} : Finset P) ⊆ s := insert_subset hx (singleton_subset_iff.mpr hy)
  have h₂ : 2 ≤ rk W {x,y} := rk_two hr hone hc (by simp) (by simp) hne
  have he := van_eq_of_rank hu (hd.trans h₂)
  let B := (f y - f x) / (r y - r x)
  let A := f x - B * r x
  have hx' : f x = A + B * r x := (sub_add_cancel _ _).symm
  have hy' : f y = A + B * r y := by
    have hb : B * (r y - r x) = f y - f x :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr (hr.ne hne))
    rw [mul_sub] at hb
    dsimp only [A]
    rw [sub_add_eq_add_sub, add_sub_assoc, hb, add_comm, sub_add_cancel]
  have hv : f - (A • (1 : P → E) + B • r) ∈ van W {x,y} := by
    refine van_mem.mpr ⟨W.sub_mem hf (W.add_mem (W.smul_mem _ hone) (W.smul_mem _ hc)), ?_⟩
    intro z hz
    rcases mem_insert.mp hz with hzx | hzy
    · simpa [hzx, sub_eq_zero] using hx'
    · simpa [mem_singleton.mp hzy, sub_eq_zero] using hy'
  rw [he] at hv
  exact ⟨A, B, fun z hz => by simpa [sub_eq_zero] using (van_mem.mp hv).2 z hz⟩

end CST2.Growth
#print axioms CST2.Growth.van_eq_of_rank
#print axioms CST2.Growth.rk_strict
#print axioms CST2.Growth.rk_two
#print axioms CST2.Growth.low_rank
