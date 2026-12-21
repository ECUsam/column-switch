import FlowSupplyLog

/-! Prefix nonanticipation on a dependent tape. The comparison uses only
the keys read by the *first* run. The other run need not have the same
schedule a priori. A repeated key uses its original answer, and a stopped
machine can be padded without creating a new entry. -/
noncomputable section
namespace CST2.PrefixStable

open FreshOrder GateOrder FlowSupplyLog

variable {J H : Type} [DecidableEq J] {Y : J → Type}
    (M : Machine Y H) (s : H) (x y : ∀ j, Y j) {n i : ℕ}

theorem prior (le : i ≤ n) : keys M x i s ⊆ keys M x n s := by
  induction le with
  | refl => exact fun _ hk => hk
  | step _ ih =>
    intro k hk
    exact (GatePath.seen M s x _ k).mpr (.inl (ih hk))

theorem lockstep (h : ∀ k ∈ keys M x n s, x k = y k) :
    state M x n s = state M y n s ∧ book M s x n = book M s y n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨hs,hb⟩ := ih fun k hk => h k ((GatePath.seen M s x n k).mpr (.inl hk))
    cases hp : M.pick (state M x n s) with
    | none =>
      rw [advance M s x,advance M s y,book,book,← hs,hp]
      exact ⟨rfl,hb⟩
    | some k =>
      have hk : k ∈ keys M x (n+1) s := by
        apply (GatePath.seen M s x n k).mpr
        by_cases old : k ∈ keys M x n s
        · exact .inl old
        · exact .inr ⟨hp,old⟩
      have hp' : M.pick (state M y n s) = some k := hs ▸ hp
      rw [stored M s x hp,stored M s y hp',advance M s x,advance M s y,
        ← hs,hp,hb]
      simp only [h k hk, and_self]

/-- The first-visit book is a complete record of the tape restriction:
equal control states alone would not imply equality of observed answers. -/
theorem fiber (n : ℕ) :
    book M s x n = book M s y n ↔ ∀ k ∈ keys M x n s, x k = y k := by
  constructor
  · intro eq k hk
    cases he : book M s x n k with
    | none => exact ((absent_iff M s x n k).mp he hk).elim
    | some pair =>
      obtain ⟨z,u⟩ := pair
      have he' := he
      rw [eq] at he'
      obtain ⟨_,_,_,_,hx⟩ := visit M s x he
      obtain ⟨_,_,_,_,hy⟩ := visit M s y he'
      exact hx.symm.trans hy
  · exact fun h => (lockstep M s x y h).2

theorem through (h : ∀ k ∈ keys M x n s, x k = y k) (le : i ≤ n) :
    state M x i s = state M y i s ∧ book M s x i = book M s y i ∧
    M.pick (state M x i s) = M.pick (state M y i s) ∧
    keys M x i s = keys M y i s := by
  obtain ⟨hs,hb⟩ := lockstep M s x y (n := i) fun k hk => h k (prior M s x le hk)
  refine ⟨hs,hb,congrArg M.pick hs,?_⟩
  ext k
  apply not_iff_not.mp
  rw [← absent_iff M s x i k,← absent_iff M s y i k,hb]

theorem output {U : Type*} (f : H → U)
    (h : ∀ k ∈ keys M x n s, x k = y k) (le : i ≤ n) :
    f (state M x i s) = f (state M y i s) :=
  congrArg f (through M s x y h le).1

end CST2.PrefixStable

#print axioms CST2.PrefixStable.prior
#print axioms CST2.PrefixStable.lockstep
#print axioms CST2.PrefixStable.fiber
#print axioms CST2.PrefixStable.through
#print axioms CST2.PrefixStable.output
