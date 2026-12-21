import Filtration

/-!
Appendix A.4. Histories remember the four successive draws. Each event
is a predicate of the prefix available before the next challenge. The
sample space may have additional coordinates invisible to the history.
-/
namespace CST2.Prefix
open CST2.Filtration

variable {Ω A B C D : Type}
  (z : Ω → A) (batch : Ω → B) (r : Ω → C) (s : Ω → D)

/-- Later indices retain exactly the four observed coordinates. -/
def history : ℕ → Setoid Ω
  | 0 => ⊤
  | 1 => Setoid.ker z
  | 2 => Setoid.ker fun x => (z x, batch x)
  | 3 => Setoid.ker fun x => ((z x, batch x), r x)
  | _ + 4 => Setoid.ker fun x => (((z x, batch x), r x), s x)

@[simp] theorem history_zero : history z batch r s 0 = ⊤ := rfl

theorem refinements : ∀ u, history z batch r s (u+1) ≤ history z batch r s u
  | 0 => le_top
  | 1 => fun _ _ h => congrArg Prod.fst h
  | 2 => fun _ _ h => congrArg Prod.fst h
  | 3 => fun _ _ h => congrArg Prod.fst h
  | _ + 4 => le_rfl

variable (e₁ : A → B → Prop) (e₂ : A → B → C → Prop) (e₃ : A → B → C → D → Prop)

/-- The predicates quantify over possible replies within a fixed prefix. -/
def events : ℕ → Ω → Prop
  | 1, x => e₁ (z x) (batch x)
  | 2, x => e₂ (z x) (batch x) (r x)
  | 3, x => e₃ (z x) (batch x) (r x) (s x)
  | _, _ => False

theorem measurable : ∀ i ∈ ({1,2,3} : Finset ℕ), ∀ x y,
    (history z batch r s (i+1)).r x y →
      (events z batch r s e₁ e₂ e₃ i x ↔ events z batch r s e₁ e₂ e₃ i y) := by
  intro i hi x y h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl
  · change (z x,batch x) = (z y,batch y) at h
    obtain ⟨hz,hb⟩ := Prod.mk.inj h
    simp only [events, hz, hb]
  · change ((z x,batch x),r x) = ((z y,batch y),r y) at h
    obtain ⟨hzb,hr⟩ := Prod.mk.inj h
    obtain ⟨hz,hb⟩ := Prod.mk.inj hzb
    simp only [events, hz, hb, hr]
  · change (((z x,batch x),r x),s x) = (((z y,batch y),r y),s y) at h
    obtain ⟨hzbr,hs⟩ := Prod.mk.inj h
    obtain ⟨hzb,hr⟩ := Prod.mk.inj hzbr
    obtain ⟨hz,hb⟩ := Prod.mk.inj hzb
    simp only [events, hz, hb, hr, hs]

/-- An ordinary failure and a crossing need not be independent. -/
theorem avg_union_le [Fintype Ω] (R : Setoid Ω) (P Q : Ω → Prop) (x : Ω) :
    avg R (ind (fun y => P y ∨ Q y)) x ≤ avg R (ind P) x + avg R (ind Q) x := by
  rw [← avg_add R (ind P) (ind Q) x]
  apply avg_mono
  intro y _
  by_cases hp : P y <;> by_cases hq : Q y <;> simp [ind, hp, hq]

end CST2.Prefix

#print axioms CST2.Prefix.history_zero
#print axioms CST2.Prefix.refinements
#print axioms CST2.Prefix.measurable
#print axioms CST2.Prefix.avg_union_le
