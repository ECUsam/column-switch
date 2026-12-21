import TreeSpent

/-! Replace every input tag by its zero-based place in a shared
external register file. Values remain in the original order. -/
open scoped Classical
noncomputable section
namespace CST2.FuelTreeStamp
set_option maxHeartbeats 980000

variable {t : ℕ} {V : Type}
abbrev Entry (t : ℕ) (V : Type) := (Fin t ⊕ ℕ) × V

def stamp : ℕ → List (Entry t V) → List (Entry t V)
  | _, [] => []
  | n, e :: es => (Sum.inr n,e.2) :: stamp (n+1) es

theorem values (n : ℕ) (xs : List (Entry t V)) :
    (stamp n xs).map Prod.snd = xs.map Prod.snd := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih => simp only [stamp,List.map_cons,ih]

theorem mark (n : ℕ) (xs : List (Entry t V)) (i : Fin t ⊕ ℕ) :
    i ∈ (stamp n xs).map Prod.fst ↔ ∃ j, i = Sum.inr j ∧ n ≤ j ∧ j < n + xs.length := by
  induction xs generalizing n with
  | nil => simp [stamp]
  | cons x xs ih =>
    simp only [stamp,List.map_cons,List.mem_cons,ih,List.length_cons]
    constructor
    · rintro (e | ⟨j,e,lo,hi⟩)
      · exact ⟨n,e,le_rfl,by omega⟩
      · exact ⟨j,e,by omega,by omega⟩
    · rintro ⟨j,e,lo,hi⟩
      by_cases h : j = n
      · exact Or.inl (h ▸ e)
      · exact Or.inr ⟨j,e,by omega,by omega⟩

theorem unique (n : ℕ) (xs : List (Entry t V)) :
    ((stamp n xs).map Prod.fst).Nodup := by
  induction xs generalizing n with
  | nil => simp [stamp]
  | cons x xs ih =>
    rw [stamp,List.map_cons,List.nodup_cons]
    refine ⟨?_,ih _⟩
    intro h
    obtain ⟨j,e,hlo,_⟩ := (mark _ _ _).mp h
    have eq : n = j := Sum.inr.inj e
    omega

theorem sequence (n : ℕ) (xs : List (Entry t V)) :
    (stamp n xs).map Prod.fst = (List.range' n xs.length).map Sum.inr := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    simp only [stamp,List.map_cons,List.length_cons,List.range'_succ,ih]

end CST2.FuelTreeStamp
#print axioms CST2.FuelTreeStamp.values
#print axioms CST2.FuelTreeStamp.mark
#print axioms CST2.FuelTreeStamp.unique
#print axioms CST2.FuelTreeStamp.sequence
