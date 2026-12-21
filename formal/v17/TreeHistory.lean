import TreeCount

/-! Appendix B.2. The targets at a fresh tree input depend only on
the already exposed log, the current address and the previously
registered roots. Two continuations can have different final numbers
of tree queries, protocol streams, external inputs and registrations. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.TreeHistory
open TreeFreeze TreeCount ProductAverage

variable {S B D : Type} {M M' r r' : ℕ}
variable (L : Fin M → Entry S B D) (A : Registers S D r)

/-- Prior information for querying coordinate k. The active view contains
the k earlier rows, the input address, and the roots already registered.
The current digest and final budgets do not occur in the active view. -/
def view (k : ℕ) :
    Option ((Fin k → Entry S B D) × Address S × (S → D → Prop)) :=
  if hk : k < M then
    some ((fun j => L ⟨j.val,lt_trans j.isLt hk⟩), (L ⟨k,hk⟩).addr,
      (fun s h => ∃ i, ∃ t ≤ k, A i s = some (t,h)))
  else none

variable (L' : Fin M' → Entry S B D) (A' : Registers S D r')
variable [DecidableEq S] [DecidableEq D] (slot : B → Bool → D)

/-- Transfer the single target of an older query to a second execution. -/
theorem earlier_subset {k : ℕ} (hk : k < M) (hk' : k < M')
    (lines : ∀ j : Fin k, L ⟨j.val,lt_trans j.isLt hk⟩ =
      L' ⟨j.val,lt_trans j.isLt hk'⟩)
    (addr : (L ⟨k,hk⟩).addr = (L' ⟨k,hk'⟩).addr) :
    earlier L slot ⟨k,hk⟩ ⊆ earlier L' slot ⟨k,hk'⟩ := by
  intro h hh
  obtain ⟨i,hf,rfl⟩ := mem_image.mp hh
  obtain ⟨hi,ha⟩ := (mem_filter.mp hf).2
  have lt : i.val < k := hi
  let j : Fin M' := ⟨i.val,lt_trans lt hk'⟩
  have eq : L i = L' j := lines ⟨i.val,lt⟩
  refine mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,lt,?_⟩,?_⟩
  · rw [addr,eq] at ha
    exact ha
  · rw [addr,eq]

variable [Fintype D]

/-- Equal observed prefixes imply equal padded targets. In particular,
knowledge of the final number of queries is unnecessary. -/
theorem targets_eq (k : ℕ) (hv : view L A k = view L' A' k) :
    padded L slot (first M A) k = padded L' slot (first M' A') k := by
  by_cases hk : k < M
  · have hk' : k < M' := by
      by_contra bad
      simp [view,hk,bad] at hv
    simp only [view,dite_eq_left hk,dite_eq_left hk',Option.some.injEq,Prod.mk.injEq] at hv
    obtain ⟨hl,ha,hr⟩ := hv
    have old := Subset.antisymm
      (earlier_subset L L' slot hk hk' (congrFun hl) ha)
      (earlier_subset L' L slot hk' hk (congrFun hl.symm) ha.symm)
    have reg : ∀ s, known (first M A) s k = known (first M' A') s k := by
      intro s
      ext h
      rw [first_iff A s h hk.le,first_iff A' s h hk'.le]
      exact Iff.of_eq (congrFun (congrFun hr s) h)
    rw [padded,padded,dite_eq_left hk,dite_eq_left hk',targets,targets,old,ha]
    simp only [reg]
  · have hk' : ¬ k < M' := by
      intro bad
      simp [view,hk,bad] at hv
    simp only [padded,dite_eq_right hk,dite_eq_right hk']

variable {Ω X V : Type} [Fintype Ω] [Fintype X]

/-- The fresh-coordinate presentation may vary with the ordinal of the
input. The only causality hypothesis is that varying its output alone
leaves the observed prefix unchanged. The tree event covers any number
of authentication checks using the same ordered log. -/
theorem ordered [Nonempty D] (K : ℕ) (m : Ω → ℕ)
    (lines : ∀ w, Fin (m w) → Entry S B D) (e : ℕ → Ω ≃ X × D)
    (decode : S → List Bool → B → Option V)
    (N U : Ω → ℕ) (R : ∀ w, Registers S D (N w + U w))
    (hm : ∀ w, m w ≤ K)
    (out : ∀ w (i : Fin (m w)), (lines w i).out = (e i.val w).2)
    (causal : ∀ k, k < K → ∀ x u v,
      let history := fun w => view (lines w) (R w) k
      history ((e k).symm (x,u)) = history ((e k).symm (x,v))) :
    prob (fun w => Discrepancy (lines w) slot (first (m w) (R w)) decode) ≤
      (∑ w, (((m w).choose 2 + m w * (N w + U w) : ℕ) : ℚ) / Fintype.card D)
         / Fintype.card Ω := by
  refine registered slot K m lines e decode N U R hm out ?_
  intro k hk x u v
  exact targets_eq _ _ _ _ slot k (causal k hk x u v)

end CST2.TreeHistory
#print axioms CST2.TreeHistory.earlier_subset
#print axioms CST2.TreeHistory.targets_eq
#print axioms CST2.TreeHistory.ordered
