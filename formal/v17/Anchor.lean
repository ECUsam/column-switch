import Tensor
import Geometry
import Incidence
import Seed

/-!
Lemma 4.2 with finite cardinalities. The matrices use a column-first
convention. We count the union of two bad events on exactly the same
space of anchor seeds. The response point is quantified inside 'good',
so this covers a response selected after the seed is known.
-/
open Finset Module
open scoped Classical
noncomputable section
namespace CST2.Anchor
open CST2.Tensor
set_option maxHeartbeats 350000

abbrev Mat (E : Type) (a b : ℕ) := Word Bool b → Word Bool a → E

variable {E N R : Type} [Field E] {a b : ℕ}

/-- The scalar anchor γᵀXh, for γ = χ(s), h = χ(t). -/
def key (z : Word E a × Word E b) (X : Mat E a b) : E :=
  Tensor.parent a b (fun i j => X j i) z

variable (P : Finset (Mat E a b)) (S : Finset R)
  (X : R → Mat E a b) (D : R → Submodule E (Word Bool a → E))

/-- The same seed separates every pair of parents and simultaneously
bounds the number of incident directions at every point. -/
def good (m : ℕ) (z : Word E a × Word E b) : Prop :=
  Set.InjOn (key z) ↑P ∧
  ∀ y, ((S.filter fun r => Geometry.line X D (chi b) z.2 r y).image D).card < m

variable [Fintype E]

def collision {Z A Y : Type} [Fintype Z] (f : Z → A → Y) (S : Finset A) : Finset Z :=
  univ.filter fun z => ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ f z x = f z y

theorem mem_collision {Z A Y : Type} [Fintype Z] (f : Z → A → Y) (S : Finset A)
    (z : Z) (h : ¬ Set.InjOn (f z) ↑S) : z ∈ collision f S := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_contra hn
  apply h
  intro x hx y hy he
  by_contra hne
  exact hn ⟨x,hx,y,hy,hne,he⟩

theorem incident_bad {Z A Y Dir : Type} [Fintype Z] (S : Finset A) (d : A → Dir)
    (line : Z → A → Y → Prop) (t : Z) (m : ℕ)
    (h : ¬ ∀ y, ((S.filter fun r => line t r y).image d).card < m) :
    t ∈ Incidence.bad S d line m := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_contra hn
  exact h (fun y => lt_of_not_ge (fun hy => hn ⟨y,hy⟩))

/-- Union bound over unordered pairs of parents, with no independence
assumption among the pair-collision events. -/
theorem parent_count :
    Fintype.card E * (collision key P).card ≤
    P.card.choose 2 * ((a+b)*Fintype.card (Word E a × Word E b)) := by
  refine Seed.list_scaled key P (Fintype.card E)
    ((a+b)*Fintype.card (Word E a × Word E b)) ?_
  intro x _ y _ hne
  refine Tensor.pair_bound a b (fun i j => x j i) (fun i j => y j i) ?_
  intro he
  apply hne
  funext j i
  exact congrFun (congrFun he i) j

/-- The parent term and the direction term of Lemma 4.2, using exact
cardinalities of P and S. For m > n ≥ 2 the common factor on the left
is strictly positive. -/
theorem bound_of_cap (n m : ℕ) (hn : 2 ≤ n)
    (hd : ∀ r ∈ S, finrank E (D r) = 1)
    (hcap : ∀ Z, ((S.filter fun r => Geometry.orig X D r Z).image D).card ≤ n) :
    Fintype.card E * m * (m-1) * (m-n) *
        (univ.filter fun z => ¬ good P S X D m z).card ≤
      ((a+b) * P.card.choose 2 * m * (m-1) * (m-n) + b * S.card^3) *
        Fintype.card (Word E a × Word E b) := by
  let q := Fintype.card E
  let K := m * (m-1) * (m-n)
  let A := collision key P
  let B := Incidence.bad S D (Geometry.line X D (chi b)) m
  have hb : q * m * (m-1) * (m-n) * B.card ≤ b * S.card^3 * Fintype.card (Word E b) := by
    refine Incidence.bound S D (Geometry.orig X D) (Geometry.line X D (chi b))
      n m q b hn (Geometry.unique X D S hd) hcap ?_
    intro i _ j _ k _ _ _ _ hno
    exact Geometry.triple_bound X D (chi b) (Tensor.zero_count b) i j k hno
  have sub : (univ.filter fun z => ¬ good P S X D m z) ⊆ A ∪ (univ ×ˢ B) := by
    intro z hz
    by_cases ha : Set.InjOn (key z) ↑P
    · apply mem_union.mpr
      right
      refine mem_product.mpr ⟨mem_univ _,?_⟩
      apply incident_bad
      intro h
      exact (mem_filter.mp hz).2 ⟨ha,h⟩
    · apply mem_union.mpr
      left
      exact mem_collision key P z ha
  apply le_trans (Nat.mul_le_mul_left _ ((card_le_card sub).trans (card_union_le _ _)))
  rw [card_product,card_univ]
  calc
    _ = K * (q * A.card) +
        Fintype.card (Word E a) * (q * m * (m-1) * (m-n) * B.card) := by
          dsimp only [K,q]
          ring
    _ ≤ K * (P.card.choose 2 * ((a+b)*Fintype.card (Word E a × Word E b))) +
        Fintype.card (Word E a) * (b * S.card^3 * Fintype.card (Word E b)) :=
          Nat.add_le_add (Nat.mul_le_mul_left K (parent_count P)) (Nat.mul_le_mul_left _ hb)
    _ = _ := by rw [Fintype.card_prod]; dsimp only [K]; ring

/-- A nonzero residual witness in some available column for each original
direction provides the geometric degree cap. The nominal length n may be
larger than the number of available columns. -/
theorem bound [Fintype N] (n m : ℕ) (hn : 2 ≤ n)
    (hd : ∀ r ∈ S, finrank E (D r) = 1)
    (Y : N → Word Bool a → E) (eval : Mat E a b → N → Word Bool a → E)
    (hN : Fintype.card N ≤ n)
    (witness : ∀ r ∈ S, ∀ Z, Geometry.orig X D r Z →
      ∃ j, Y j - eval Z j ≠ 0 ∧ Y j - eval Z j ∈ D r) :
    Fintype.card E * m * (m-1) * (m-n) *
        (univ.filter fun z => ¬ good P S X D m z).card ≤
      ((a+b) * P.card.choose 2 * m * (m-1) * (m-n) + b * S.card^3) *
        Fintype.card (Word E a × Word E b) := by
  apply bound_of_cap P S X D n m hn hd
  intro Z
  exact (Geometry.cap X D S hd Y eval witness Z).trans hN

/-- If even the entire record set has cardinality below m, only the
parent term is needed. This also handles the small-length cases n < 2. -/
theorem bound_small (n m : ℕ) (hs : S.card ≤ n) (hm : n < m) :
    Fintype.card E * m * (m-1) * (m-n) *
        (univ.filter fun z => ¬ good P S X D m z).card ≤
      ((a+b) * P.card.choose 2 * m * (m-1) * (m-n) + b * S.card^3) *
        Fintype.card (Word E a × Word E b) := by
  have sub : (univ.filter fun z => ¬ good P S X D m z) ⊆ collision key P := by
    intro z hz
    apply mem_collision
    intro hinj
    apply (mem_filter.mp hz).2
    refine ⟨hinj, fun y => ?_⟩
    exact lt_of_le_of_lt (card_image_le.trans ((card_filter_le _ _).trans hs)) hm
  let K := m * (m-1) * (m-n)
  apply le_trans (Nat.mul_le_mul_left _ (card_le_card sub))
  calc
    _ = K * (Fintype.card E * (collision key P).card) := by dsimp only [K]; ring
    _ ≤ K * (P.card.choose 2 * ((a+b)*Fintype.card (Word E a × Word E b))) :=
      Nat.mul_le_mul_left _ (parent_count P)
    _ = ((a+b) * P.card.choose 2 * m * (m-1) * (m-n)) *
        Fintype.card (Word E a × Word E b) := by dsimp only [K]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

end CST2.Anchor

#print axioms CST2.Anchor.mem_collision
#print axioms CST2.Anchor.incident_bad
#print axioms CST2.Anchor.parent_count
#print axioms CST2.Anchor.bound_of_cap
#print axioms CST2.Anchor.bound
#print axioms CST2.Anchor.bound_small
