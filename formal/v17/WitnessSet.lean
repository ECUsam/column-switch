import Exceptional
import WitnessMass

/-! Appendix A.3. A fixed set of admissible ordered witnesses, defined
before any direction seed is drawn. The endpoint j=J has no rank sieve. -/
open Module Finset
open scoped Classical
noncomputable section
namespace CST2.Witness
open RowSpan Retain

def cap (strong : Bool) (n d : ℕ) (c : ℚ) : ℚ :=
  if strong then max ((n:ℚ)+d) (c*d) else ((n:ℚ)+1)*d

def ranks (strong : Bool) (n : ℕ) (c : ℚ) (S : ℕ → ℕ) (j : ℕ) : Finset ℕ :=
  (Icc 2 j).filter fun d => (S j : ℚ) ≤ cap strong n d c * c^(j-d-1)

def count (strong : Bool) (Q n L : ℕ) (c : ℚ) (S : ℕ → ℕ) (J j : ℕ) : ℚ :=
  if j < J then
    ∑ d ∈ ranks strong n c S j, (j.choose d:ℚ) * ((Q:ℚ)*L)^d *
      ((L:ℚ)*n*c^(d-2))^(j-d)
  else ((Q:ℚ)*L)^j

structure Schedule (S : ℕ → ℕ) (J : ℕ) : Prop where
  large : 2 ≤ J
  zero : S 0 = 0
  first : 2 ≤ S 1
  inc : StrictMonoOn S (Set.Iic J)

variable {E P V Ω G : Type} [Field E] [AddCommGroup V] [Module E V]

def dim (r : P → E) (y : P → V) {j : ℕ} (w : Fin j → P) :=
  finrank E (Submodule.span E (Set.range (point r y ∘ w)))

def linked (fit : Ω → G → P → Prop) (j : ℕ) (z : Ω) (w : Fin j → P) : Prop :=
  ∃ g, ∀ i, fit z g (w i)

variable [Fintype P]

def witnesses (r : P → E) (y : P → V) (strong : Bool) (n : ℕ) (c : ℚ)
    (S : ℕ → ℕ) (J j : ℕ) : Finset (Fin j → P) :=
  univ.filter fun w => LinearIndependent E (doubled r (point r y) ∘ w) ∧
    (j < J → dim r y w ∈ ranks strong n c S j)

theorem mem_witnesses {r : P → E} {y : P → V} {strong : Bool} {n : ℕ} {c : ℚ}
    {S : ℕ → ℕ} {J j : ℕ} {w : Fin j → P} :
    w ∈ witnesses r y strong n c S J j ↔
    LinearIndependent E (doubled r (point r y) ∘ w) ∧
    (j < J → dim r y w ∈ ranks strong n c S j) := by simp [witnesses]

def challenges (r : P → E) (fit : Ω → G → P → Prop) (z : Ω) (g : G) :=
  (univ.filter (fit z g)).image r

def event [Fintype Ω] (r : P → E) (fit : Ω → G → P → Prop) (N : ℕ) : Finset Ω :=
  univ.filter fun z => ∃ g, N ≤ (challenges r fit z g).card

omit [Field E] in
theorem mem_event [Fintype Ω] {r : P → E} {fit : Ω → G → P → Prop} {N : ℕ} {z : Ω} :
    z ∈ event r fit N ↔ ∃ g, N ≤ (challenges r fit z g).card := by simp [event]

omit [Field E] in
/-- A reply may fit multiple messages at one challenge. Keep one of them. -/
theorem representatives (r : P → E) (fit : Ω → G → P → Prop) (z : Ω) (g : G) :
    ∃ s : Finset P, Set.InjOn r ↑s ∧ (∀ x ∈ s, fit z g x) ∧
      (challenges r fit z g).card ≤ s.card := by
  let A := challenges r fit z g
  have h : ∀ a : A, ∃ x, fit z g x ∧ r x = (a:E) := by
    intro a
    obtain ⟨x,hx,he⟩ := mem_image.mp a.prop
    exact ⟨x, (mem_filter.mp hx).2, he⟩
  choose f hf he using h
  refine ⟨univ.image f, ?_, ?_, ?_⟩
  · intro x hx y hy heq
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    exact congrArg f (Subtype.ext ((he a).symm.trans (heq.trans (he b))))
  · intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact hf a
  · have hi : Function.Injective f := fun a b hab =>
      Subtype.ext ((he a).symm.trans ((congrArg r hab).trans (he b)))
    rw [card_image_of_injective _ hi, card_univ, Fintype.card_coe]

end CST2.Witness
#print axioms CST2.Witness.mem_witnesses
#print axioms CST2.Witness.mem_event
#print axioms CST2.Witness.representatives
