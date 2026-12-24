import Lemma42

/-! Two independent anchor evaluations on a frozen table. A witness
is fixed before taking a product, including the ordered triple in the
incidence term. The response point can depend on both seeds. -/
open Finset Module
open scoped Classical
noncomputable section
namespace CST2.MotherAnchor
open Tensor Lift Coordinates RecordGeometry Anchor
set_option maxHeartbeats 470000

theorem square {Z : Type} [Fintype Z] (p : Z → Prop) (r : Z × Z → Prop)
    (h : ∀ z, r z → p z.1 ∧ p z.2) {Q d : ℕ}
    (hp : Q * (univ.filter p).card ≤ d * Fintype.card Z) :
    Q^2 * (univ.filter r).card ≤ d^2 * Fintype.card (Z × Z) := by
  have sub : univ.filter r ⊆ (univ.filter p) ×ˢ (univ.filter p) := by
    intro z hz
    obtain ⟨h₁,h₂⟩ := h z (mem_filter.mp hz).2
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,h₁⟩,mem_filter.mpr ⟨mem_univ _,h₂⟩⟩
  apply (Nat.mul_le_mul_left _ (card_le_card sub)).trans
  rw [card_product, Fintype.card_prod, ← sq, ← sq, ← mul_pow, ← mul_pow]
  exact Nat.pow_le_pow_left hp _

abbrev Draw (E : Type) (a b : ℕ) := Word E a × Word E b
abbrev Pair (E : Type) (a b : ℕ) := Draw E a b × Draw E a b
variable {E R : Type} [Field E] {a b : ℕ}

def keys (z : Pair E a b) (x : Mat E a b) : E × E := (key z.1 x,key z.2 x)

variable (P : Finset (Mat E a b)) (S : Finset R)
  (X : R → Mat E a b) (D : R → Submodule E (Word Bool a → E))

def lines (z : Pair E a b) (i : R) (y : (Word Bool a → E) × (Word Bool a → E)) : Prop :=
  Geometry.line X D (chi b) z.1.2 i y.1 ∧ Geometry.line X D (chi b) z.2.2 i y.2

def good (m : ℕ) (z : Pair E a b) : Prop :=
  Set.InjOn (keys z) ↑P ∧ ∀ y, ((S.filter fun r => lines X D z r y).image D).card < m

variable [Fintype E]

theorem parents :
    Fintype.card E ^ 2 * (collision keys P).card ≤
    P.card.choose 2 * ((a+b)^2 * Fintype.card (Pair E a b)) := by
  refine Seed.list_scaled keys P (Fintype.card E ^ 2) ((a+b)^2 * Fintype.card (Pair E a b)) ?_
  intro x _ y _ hne
  refine square (fun z => key z x = key z y) (fun z => keys z x = keys z y) ?_ ?_
  · exact fun _ h => Prod.mk.inj h
  refine Tensor.pair_bound a b (fun i j => x j i) (fun i j => y j i) ?_
  intro he
  exact hne (funext fun j => funext fun i => congrFun (congrFun he i) j)

/-- Use the same decision procedure as the general incidence lemma. -/
def event {Z : Type} [Fintype Z] (p : Z → Prop) := univ.filter p

theorem event_mem {Z : Type} [Fintype Z] (p : Z → Prop) (x : Z) :
    x ∈ event p ↔ p x := by simp [event]

theorem triple (i j k : R)
    (hno : ¬ ∃ Z, Geometry.orig X D i Z ∧ Geometry.orig X D j Z ∧ Geometry.orig X D k Z) :
    Fintype.card E ^ 2 *
      (event fun z => ∃ y, lines X D z i y ∧ lines X D z j y ∧ lines X D z k y).card ≤
      b^2 * Fintype.card (Pair E a b) := by
  let p := fun t => ∃ y, Geometry.line X D (chi b) t i y ∧
      Geometry.line X D (chi b) t j y ∧ Geometry.line X D (chi b) t k y
  refine square (Q := Fintype.card E) (d := b) (fun z : Draw E a b => p z.2)
    (fun z => ∃ y, lines X D z i y ∧ lines X D z j y ∧ lines X D z k y) ?_ ?_
  · rintro z ⟨y,hi,hj,hk⟩
    exact ⟨⟨y.1,hi.1,hj.1,hk.1⟩,⟨y.2,hi.2,hj.2,hk.2⟩⟩
  · have h : (event fun z : Draw E a b => p z.2) ⊆
        (univ : Finset (Word E a)) ×ˢ event p :=
      fun _ hz => mem_product.mpr ⟨mem_univ _,(event_mem p _).mpr ((event_mem (fun z : Draw E a b => p z.2) _).mp hz)⟩
    apply (Nat.mul_le_mul_left _ (card_le_card h)).trans
    rw [card_product,card_univ,Fintype.card_prod,mul_left_comm,mul_left_comm b]
    exact Nat.mul_le_mul_left _ (Geometry.triple_bound X D (chi b) (Tensor.zero_count b) i j k hno)

theorem bound (n m : ℕ) (hn : 2 ≤ n)
    (hd : ∀ r ∈ S, finrank E (D r) = 1)
    (hcap : ∀ Z, ((S.filter fun r => Geometry.orig X D r Z).image D).card ≤ n) :
    Fintype.card E^2 * m * (m-1) * (m-n) *
        (univ.filter fun z => ¬ good P S X D m z).card ≤
      ((a+b)^2 * P.card.choose 2 * m * (m-1) * (m-n) + b^2 * S.card^3) *
        Fintype.card (Pair E a b) := by
  let A := collision keys P
  let B := Incidence.bad S D (lines X D) m
  have sub : (univ.filter fun z => ¬ good P S X D m z) ⊆ A ∪ B := by
    intro z hz
    apply mem_union.mpr
    by_cases ha : Set.InjOn (keys z) ↑P
    · exact Or.inr (incident_bad S D (lines X D) z m (fun h => (mem_filter.mp hz).2 ⟨ha,h⟩))
    · exact Or.inl (mem_collision keys P z ha)
  have hb : Fintype.card E^2 * m * (m-1) * (m-n) * B.card ≤
      b^2 * S.card^3 * Fintype.card (Pair E a b) := Incidence.bound S D (Geometry.orig X D) (lines X D)
    n m (Fintype.card E ^ 2) (b ^ 2) hn (Geometry.unique X D S hd) hcap
    (fun i _ j _ k _ _ _ _ hno => triple X D i j k hno)
  apply le_trans (Nat.mul_le_mul_left _ ((card_le_card sub).trans (card_union_le _ _)))
  let K := m * (m-1) * (m-n)
  calc
    _ = K * (Fintype.card E^2 * A.card) +
        Fintype.card E^2 * m * (m-1) * (m-n) * B.card := by dsimp only [K]; ring
    _ ≤ K * (P.card.choose 2 * ((a+b)^2 * Fintype.card (Pair E a b))) +
        b^2 * S.card^3 * Fintype.card (Pair E a b) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (parents P)) hb
    _ = _ := by dsimp only [K]; ring

end CST2.MotherAnchor
#print axioms CST2.MotherAnchor.square
#print axioms CST2.MotherAnchor.parents
#print axioms CST2.MotherAnchor.event_mem
#print axioms CST2.MotherAnchor.triple
#print axioms CST2.MotherAnchor.bound
