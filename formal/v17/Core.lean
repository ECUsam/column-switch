import RankGrowth
import Isolated

/-! Consequences of unchanged restriction rank growth for the second rank argument. -/

open Module Finset
open scoped Classical
namespace CST2.Core
open CST2.Growth CST2.Isolated

variable {E P : Type} [Field E] [Fintype P] {W : Submodule E (P → E)}
  {s u : Finset P} {r f : P → E}

/-- At zero growth the constant vector provides a witness nonzero everywhere. -/
theorem zero_gap (hr : Function.Injective r) (h : gap r W s = 0)
    (hone : (1 : P → E) ∈ W) : s.card ≤ finrank E W := by
  have hfull : s.filter (isolated W s) = s := by
    apply filter_eq_self.mpr
    intro x hx
    exact of_closed hr (fun _ hf => gap_zero_lift h hf) hx hone one_ne_zero
  have hc := CST2.Isolated.card_le W s
  rw [hfull] at hc
  exact hc

/-- If restriction to u preserves growth, every coordinate outside the isolated
set is determined by the values on u. This is its kernel formulation. -/
theorem vanish (hr : Function.Injective r) (hu : u ⊆ s)
    (h : gap r W s ≤ gap r W u) {x : P} (hx : x ∈ s)
    (hn : ¬ isolated W s x) (hf : f ∈ van W u) : f x = 0 := by
  by_contra hne
  obtain ⟨v, hv, hvx, hz⟩ := of_closed hr (fun _ hg => gap_lift hu h hg) hx hf hne
  exact hn ⟨v, (van_mem.mp hv).1, hvx, hz⟩

end CST2.Core
#print axioms CST2.Core.zero_gap
#print axioms CST2.Core.vanish

