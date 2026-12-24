import StreamLabels

/-! Finite horizons suffice. Successful restrictions charge words of
the same source stream, including nested rejection of full-degree points. -/
noncomputable section
open scoped Classical
namespace RationalSwitch.Stream
namespace Parser

variable {X A B : Type} {p : Parser X A} {q : Parser X B} {d e : ℕ}

/-- At least d words were consumed. -/
def Costs (p : Parser X A) (d : ℕ) : Prop :=
  ∀ {xs a ys}, p.read xs = some (a,ys) → ys.length + d ≤ xs.length

theorem one_cost (v : X ≃ A × B) : Costs (one v) 1 := by
  intro xs a ys h
  cases xs <;> cases h
  exact le_rfl

theorem Costs.map (u : Costs p d) (v : A ≃ B) : Costs (p.map v) d := by
  intro xs a ys h
  cases hx : p.read xs with
  | none => simp [Parser.map,hx] at h
  | some t =>
    obtain ⟨x,r⟩ := t
    simp only [Parser.map,hx,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
    rw [← h.2]; exact u hx

theorem Costs.pair (u : Costs p d) (v : Costs q e) : Costs (p.pair q) (d+e) := by
  intro xs a ys h
  cases hx : p.read xs with
  | none => simp [Parser.pair,hx] at h
  | some t =>
    obtain ⟨x,r⟩ := t
    cases hy : q.read r with
    | none => simp [Parser.pair,hx,hy] at h
    | some s =>
      obtain ⟨b,z⟩ := s
      simp only [Parser.pair,hx,Option.bind_some,hy,Option.map_some,Option.some.injEq,
        Prod.mk.injEq] at h
      rw [← h.2]
      have := u hx
      have := v hy
      omega

theorem Costs.retry (u : Costs p d) (ok : A → Prop) (fuel : ℕ) :
    Costs (p.retry ok fuel) d := by
  induction fuel with
  | zero => intro xs a ys h; cases h
  | succ n ih =>
    intro xs a ys h
    cases hx : p.read xs with
    | none => simp [Parser.retry,check,hx] at h
    | some s =>
      obtain ⟨b,z⟩ := s
      by_cases hb : ok b
      · simp only [Parser.retry,check,hx,Option.bind_some,dite_eq_left hb,
          Option.some.injEq,Prod.mk.injEq] at h
        rw [← h.2]; exact u hx
      · simp only [Parser.retry,check,hx,Option.bind_some,dite_eq_right hb] at h
        have := ih h
        have := u hx
        omega

theorem Costs.many (u : Costs p d) (n : ℕ) : Costs (p.many n) (n*d) := by
  induction n with
  | zero =>
    intro xs a ys h
    simp [Parser.many,Parser.map,unit] at h
    rw [← h.2,zero_mul,Nat.add_zero]
  | succ n ih =>
    rw [Parser.many, Nat.succ_mul, Nat.add_comm (n*d) d]
    exact Costs.map (Costs.pair u ih) _

/-- On a stream of length at most n, increasing the retry limit to any
larger bound does not alter even the residual suffix or exhaustion. -/
theorem retry_stable (u : Costs p d) (pos : 0 < d) (ok : A → Prop)
    {xs : List X} {n m : ℕ} (h : xs.length ≤ n) (hm : n ≤ m) :
    (p.retry ok n).read xs = (p.retry ok m).read xs := by
  induction n generalizing xs m with
  | zero =>
    cases m with
    | zero => rfl
    | succ m =>
      cases hx : p.read xs with
      | none => simp [retry,check,empty,hx]
      | some s => obtain ⟨a,ys⟩ := s; have := u hx; omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      cases hx : p.read xs with
      | none => simp [retry,check,hx]
      | some s =>
        obtain ⟨a,ys⟩ := s
        have := u hx
        have eq := ih (xs := ys) (m := m) (by omega) (by omega)
        simp [retry,check,hx,eq]

end Parser

theorem limb_cost (k : Bool) (fuel : ℕ) : (limb k fuel).Costs 1 :=
  Parser.Costs.map (Parser.Costs.retry (Parser.one_cost _) _ _) _

theorem index_cost (l : Bool) (fuel : ℕ) : (headIndex l fuel).Costs 1 :=
  Parser.Costs.map (Parser.Costs.retry (Parser.one_cost _) _ _) _

theorem extension_cost {B K : Type} {k : Bool} (e : Packing B K k) (fuel : ℕ) :
    (e.ext fuel).Costs 6 :=
  Parser.Costs.map (Parser.Costs.many (Parser.Costs.map (limb_cost k fuel) e.residue) 6) e.tower

end RationalSwitch.Stream