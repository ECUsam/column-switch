import LocalFold
import ActualPoints

/-! Appendix A.3. Outside the three chargeable events, a folded message
has a parent explaining every matching leaf. Its polynomial, rather
than only its value at the drawn challenge, is fixed by the reply. -/
open Polynomial Finset
open scoped Classical
noncomputable section
namespace CST2.Restore
open LocalFold
set_option maxHeartbeats 800000

variable {E I V U : Type} [Field E] [AddCommGroup V] [Module E V]
  [AddCommGroup U] [Module E U] [Fintype E] [Fintype I] [Fintype V]
  {D : I → V →ₗ[E] U} {F₀ F₁ : I → U} {present : Finset I} {T L S d : ℕ}
  {w₀ w₁ h₀ h₁ : V →ₗ[E] E} {g : E[X]} {r : E} {y : V}

/-- Evaluate the actual folded weight on the asserted folded row. -/
def claim (w₀ w₁ h₀ h₁ : V →ₗ[E] E) (r : E) (y : V) : E :=
  ((1-r) • w₀ + r • w₁ + (r*(1-r)) • (h₀ + r • h₁)) y

/-- Counting the image charges a challenge only once, irrespective of
how many exceptional points the reply explains at that challenge. -/
def ex (D : I → V →ₗ[E] U) (F₀ F₁ : I → U) (present : Finset I) (T : ℕ)
    (w₀ w₁ h₀ h₁ : V →ₗ[E] E) (g : E[X]) : Finset E :=
  ((ActualPoints.points D F₀ F₁ present T).filter fun p =>
    g.eval p.1 = claim w₀ w₁ h₀ h₁ p.1 p.2).image Prod.fst

theorem mem_ex :
    r ∈ ex D F₀ F₁ present T w₀ w₁ h₀ h₁ g ↔
    ∃ y, (r,y) ∈ ActualPoints.points D F₀ F₁ present T ∧
      g.eval r = claim w₀ w₁ h₀ h₁ r y := by
  constructor
  · intro h
    obtain ⟨⟨s,y⟩,hs,hr⟩ := mem_image.mp h
    change s = r at hr
    subst s
    exact ⟨y, mem_filter.mp hs⟩
  · rintro ⟨y,h⟩
    exact mem_image.mpr ⟨(r,y), mem_filter.mpr h, rfl⟩

def parents (D : I → V →ₗ[E] U) (F₀ F₁ : I → U) (present : Finset I)
    (T : ℕ) : Finset (V × V) :=
  univ.filter fun x => T ≤ (univ.filter fun i =>
    i ∈ present ∧ D i x.1 = F₀ i ∧ D i x.2 = F₁ i).card

omit [Fintype E] in
theorem mem_parents {x : V × V} :
    x ∈ parents D F₀ F₁ present T ↔ T ≤ (univ.filter fun i =>
      i ∈ present ∧ D i x.1 = F₀ i ∧ D i x.2 = F₁ i).card := by
  simp only [parents, mem_filter, mem_univ, true_and]

omit [Fintype E] in
/-- The agreement set may be given by a subset of the actual matches. -/
theorem subset_list (hL : ActualPoints.ListBound D present T L)
    (F : I → U) (xs : Finset V)
    (h : ∀ x ∈ xs, ∃ s : Finset I, T ≤ s.card ∧ ∀ i ∈ s, i ∈ present ∧ D i x = F i) :
    xs.card ≤ L := by
  apply le_trans _ (hL F)
  apply card_le_card
  intro x hx
  obtain ⟨s,hs,hh⟩ := h x hx
  exact mem_filter.mpr ⟨mem_univ _,hs.trans (card_le_card
    (fun i hi => mem_filter.mpr ⟨mem_univ _,hh i hi⟩))⟩

omit [Fintype E] in
/-- The simultaneous list certificate is applied to ordered parent pairs. -/
theorem parents_card (F₀ F₁ : I → U)
    (hL : ActualPoints.ListBound (fun i => (D i).prodMap (D i)) present T L) :
    (parents D F₀ F₁ present T).card ≤ L := by
  apply subset_list hL (fun i => (F₀ i,F₁ i))
  intro x hx
  refine ⟨_,mem_parents.mp hx,?_⟩
  intro i hi
  obtain ⟨_,hp,hx₀,hx₁⟩ := mem_filter.mp hi
  exact ⟨hp,Prod.ext hx₀ hx₁⟩

def accident (D : I → V →ₗ[E] U) (F₀ F₁ : I → U) (present : Finset I) (T : ℕ)
    (w₀ w₁ h₀ h₁ : V →ₗ[E] E) (g : E[X]) : Finset E :=
  bad (ex D F₀ F₁ present T w₀ w₁ h₀ h₁ g) (parents D F₀ F₁ present T)
    (fun x => reply w₀ w₁ h₀ h₁ x.1 x.2) g

theorem first_charge
    (hX : (ex D F₀ F₁ present T w₀ w₁ h₀ h₁ g).card < S)
    (hL : (parents D F₀ F₁ present T).card ≤ L) (hg : g.natDegree ≤ 4) :
    ((accident D F₀ F₁ present T w₀ w₁ h₀ h₁ g).card : ℚ) / Fintype.card E ≤
      ((S:ℚ) + 2 + L*4) / Fintype.card E := by
  unfold accident
  exact prob_bad hX hL (fun _ _ => reply_degree ..) hg

theorem later_charge
    (hX : (ex D F₀ F₁ present T w₀ w₁ 0 0 g).card < S)
    (hL : (parents D F₀ F₁ present T).card ≤ L) (hg : g.natDegree ≤ 2) :
    ((accident D F₀ F₁ present T w₀ w₁ 0 0 g).card : ℚ) / Fintype.card E ≤
      ((S:ℚ) + 2 + L*2) / Fintype.card E := by
  unfold accident
  exact prob_bad hX hL (fun _ _ => plain_degree ..) hg

/-- A good fresh draw simultaneously restores all matching messages
whose scalar equation holds, even those chosen after the draw. -/
theorem restore (ok : r ∉ accident D F₀ F₁ present T w₀ w₁ h₀ h₁ g)
    (ht : T ≤ (univ.filter fun i =>
      Affine.hit Prod.fst Prod.snd D F₀ F₁ present i (r,y)).card)
    (fit : g.eval r = claim w₀ w₁ h₀ h₁ r y) :
    ∃ x ∈ parents D F₀ F₁ present T, y = (1-r) • x.1 + r • x.2 ∧
      (∀ i, Affine.hit Prod.fst Prod.snd D F₀ F₁ present i (r,y) ↔
        i ∈ present ∧ D i x.1 = F₀ i ∧ D i x.2 = F₁ i) ∧
      g = reply w₀ w₁ h₀ h₁ x.1 x.2 ∧
      g.eval 0 + g.eval 1 = w₀ x.1 + w₁ x.2 ∧
      g.coeff 3 = h₀ (x.1 - x.2) + h₁ (x.2 - (2:E) • x.1) := by
  unfold accident at ok
  obtain ⟨hno,h0,h1⟩ := avoid ok
  have hl : ¬ Affine.NoLift Prod.fst Prod.snd D F₀ F₁ present (r,y) := by
    intro hbad
    exact hno (mem_ex.mpr ⟨y,ActualPoints.mem_points.mpr ⟨h0,h1,ht,hbad⟩,fit⟩)
  obtain ⟨a,b,he,hboth⟩ := not_not.mp hl
  change y = (1-r) • a + r • b at he
  have hs : ∀ i, Affine.hit Prod.fst Prod.snd D F₀ F₁ present i (r,y) ↔
      i ∈ present ∧ D i a = F₀ i ∧ D i b = F₁ i := by
    intro i
    constructor
    · exact fun hi => ⟨hi.1,hboth i hi⟩
    · rintro ⟨hp,ha,hb⟩
      refine ⟨hp,?_⟩
      change D i y = (1-r) • F₀ i + r • F₁ i
      rw [he, map_add, map_smul, map_smul, ha, hb]
  have hp : (a,b) ∈ parents D F₀ F₁ present T := by
    apply mem_parents.mpr
    exact ht.trans (card_le_card (fun i hi =>
      mem_filter.mpr ⟨mem_univ _,(hs i).mp (mem_filter.mp hi).2⟩))
  have hval : (reply w₀ w₁ h₀ h₁ a b).eval r = g.eval r := by
    rw [reply_eval, fit, he, claim]
  have hid : g = reply w₀ w₁ h₀ h₁ a b := (identity_of_good ok hp hval).symm
  refine ⟨(a,b),hp,he,hs,hid,?_,?_⟩
  · rw [hid]
    exact reply_endpoints ..
  · rw [hid]
    exact reply_cubic ..

end CST2.Restore
#print axioms CST2.Restore.mem_ex
#print axioms CST2.Restore.mem_parents
#print axioms CST2.Restore.subset_list
#print axioms CST2.Restore.parents_card
#print axioms CST2.Restore.first_charge
#print axioms CST2.Restore.later_charge
#print axioms CST2.Restore.restore
