import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi

/-!
Select the first augmented rank meeting its threshold. A rank below the
chosen index captures too few points, so each independent ordered tuple
admits many extensions. The terminal index J does not require a rank cap.
-/
open Module Finset
open scoped Classical
noncomputable section
namespace CST2.Greedy

variable {P U : Type} [AddCommGroup U] [Fintype P]

def tuples (E : Type) [Field E] [Module E U] (u : P → U) (s : Finset P) (j : ℕ) :
    Finset (Fin j → P) :=
  univ.filter fun w => (∀ i, w i ∈ s) ∧ LinearIndependent E (u ∘ w)

variable {E : Type} [Field E] [Module E U] {u : P → U} {s t : Finset P} {j k : ℕ}

@[simp] theorem mem_tuples {w : Fin j → P} :
    w ∈ tuples E u s j ↔ (∀ i, w i ∈ s) ∧ LinearIndependent E (u ∘ w) := by
  simp [tuples]

theorem prepend {w : Fin k → P} {x : P}
    (hw : w ∈ tuples E u s k) (hx : x ∈ s)
    (hnew : u x ∉ Submodule.span E (Set.range (u ∘ w))) :
    (Fin.cons x w : Fin (k+1) → P) ∈ tuples E u s (k+1) := by
  obtain ⟨hall,hli⟩ := mem_tuples.mp hw
  apply mem_tuples.mpr
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => simpa using hx
    | succ i => simpa using hall i
  · have he : u ∘ (Fin.cons x w : Fin (k+1) → P) = Fin.cons (u x) (u ∘ w) := by
      funext i
      cases i using Fin.cases <;> simp
    rw [he]
    exact hli.finCons hnew

/-- The product counts ordered independent tuples with multiplicity one. -/
theorem grow (S : ℕ → ℕ) (ht : S j ≤ t.card)
    (hsmall : ∀ k < j, ∀ w ∈ tuples E u t k,
      (t.filter fun x => u x ∈ Submodule.span E (Set.range (u ∘ w))).card ≤ S k)
    (k : ℕ) (hk : k ≤ j) :
    (∏ i ∈ Finset.range k, (S j - S i)) ≤ (tuples E u t k).card := by
  induction k with
  | zero =>
    rw [Finset.prod_range_zero]
    apply card_pos.mpr
    exact ⟨Fin.elim0, mem_tuples.mpr ⟨fun i => Fin.elim0 i, linearIndependent_empty_type⟩⟩
  | succ k ih =>
    let more := fun w : Fin k → P =>
      t.filter fun x => u x ∉ Submodule.span E (Set.range (u ∘ w))
    let W := tuples E u t k
    rw [Finset.prod_range_succ]
    calc
      _ ≤ W.card * (S j - S k) := Nat.mul_le_mul_right _ (ih (Nat.le_of_succ_le hk))
      _ = ∑ _w ∈ W, (S j - S k) := by simp
      _ ≤ ∑ w ∈ W, (more w).card := by
        apply Finset.sum_le_sum
        intro w hw
        have h := hsmall k hk w hw
        have he := card_filter_add_card_filter_not
          (s := t) (fun x => u x ∈ Submodule.span E (Set.range (u ∘ w)))
        unfold more
        omega
      _ = (W.sigma more).card := (card_sigma ..).symm
      _ ≤ (tuples E u t (k+1)).card := by
        apply Finset.card_le_card_of_injOn
          (fun a : (Σ _w : Fin k → P, P) => (Fin.cons a.2 a.1 : Fin (k+1) → P))
        · intro a ha
          obtain ⟨hw,hx⟩ := mem_sigma.mp ha
          exact prepend hw (mem_filter.mp hx).1 (mem_filter.mp hx).2
        · rintro ⟨w,x⟩ _ ⟨w',x'⟩ _ he
          obtain ⟨he₁,he₂⟩ := Fin.cons_inj.mp he
          change x = x' at he₁
          change w = w' at he₂
          subst x' w'
          rfl

omit [Fintype P] in
theorem nonzero (hsize : 2 ≤ s.card)
    (h2 : ∀ t ⊆ s, 2 ≤ t.card → 2 ≤ finrank E (Submodule.span E (u '' (t:Set P))))
    {x : P} (hx : x ∈ s) : u x ≠ 0 := by
  intro hz
  obtain ⟨y,hy,hyx⟩ := exists_mem_ne hsize x
  have hs : ({y,x} : Finset P) ⊆ s := by
    intro z h
    rcases mem_insert.mp h with rfl | h'
    · exact hy
    · exact mem_singleton.mp h' ▸ hx
  have hdim := h2 _ hs (le_of_eq (card_pair hyx).symm)
  have hsub : Submodule.span E (u '' (({y,x}:Finset P) : Set P)) ≤
      Submodule.span E ({u y} : Set U) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,hz',rfl⟩
    rcases mem_insert.mp hz' with rfl|h'
    · exact Submodule.subset_span (Set.mem_singleton _)
    · rw [mem_singleton.mp h',hz]
      exact Submodule.zero_mem _
  have hc : finrank E (Submodule.span E ({u y}: Set U)) ≤ 1 := by
    simpa using finrank_span_le_card (R := E) ({u y}: Set U)
  exact (by decide : ¬ 2 ≤ 1) (hdim.trans ((Submodule.finrank_mono hsub).trans hc))

/-- The endpoint J is always available. Below J the selected subset lies
in a j-dimensional subspace because j is the first occupied threshold. -/
theorem select (E : Type) [Field E] [Module E U] [FiniteDimensional E U]
    (u : P → U) (s : Finset P)
    (S : ℕ → ℕ) (J : ℕ) (hJ : 2 ≤ J) (h0 : S 0 = 0) (h1 : 2 ≤ S 1)
    (hinc : StrictMonoOn S (Set.Iic J)) (hbig : S J ≤ s.card)
    (h2 : ∀ t ⊆ s, 2 ≤ t.card → 2 ≤ finrank E (Submodule.span E (u '' (t:Set P)))) :
    ∃ j, 2 ≤ j ∧ j ≤ J ∧ ∃ t ⊆ s, S j ≤ t.card ∧
      (j < J → finrank E (Submodule.span E (u '' (t:Set P))) ≤ j) ∧
      (∏ v ∈ Finset.range j, (S j - S v)) ≤ (tuples E u t j).card := by
  let ready := fun k : ℕ => 0 < k ∧ k ≤ J ∧ ∃ t ⊆ s, S k ≤ t.card ∧
    (k < J → finrank E (Submodule.span E (u '' (t:Set P))) ≤ k)
  have hex : ∃ k, ready k :=
    ⟨J,by omega,le_rfl,s,Subset.rfl,hbig,fun h => (Nat.lt_irrefl _ h).elim⟩
  let j := Nat.find hex
  have hj : ready j := Nat.find_spec hex
  obtain ⟨hp,hjJ,t,ht,hcard,hspan⟩ := hj
  have htwo : 2 ≤ j := by
    by_contra! hj'
    have he : j = 1 := by omega
    have hc : 2 ≤ t.card := h1.trans (he ▸ hcard)
    have hd := (h2 t ht hc).trans (hspan (by omega))
    omega
  have hs : 2 ≤ s.card :=
    h1.trans ((hinc (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr le_rfl) hJ).le.trans hbig)
  refine ⟨j,htwo,hjJ,t,ht,hcard,hspan, grow S hcard ?_ j le_rfl⟩
  intro k hk w hw
  by_cases hzero : k = 0
  · subst k
    have he : Set.range (u ∘ w) = ∅ := by simp
    rw [he, Submodule.span_empty, h0]
    apply Nat.le_of_eq
    apply card_eq_zero.mpr
    exact filter_eq_empty_iff.mpr fun x hx h => nonzero hs h2 (ht hx)
      ((Submodule.mem_bot E).mp h)
  · by_contra! hlarge
    apply Nat.find_min hex hk
    refine ⟨Nat.pos_of_ne_zero hzero,hk.le.trans hjJ,_,
      (filter_subset _ _).trans ht,hlarge.le,?_⟩
    intro _
    have hle : Submodule.span E (u '' ((t.filter fun x =>
        u x ∈ Submodule.span E (Set.range (u ∘ w))) : Set P)) ≤
        Submodule.span E (Set.range (u ∘ w)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,rfl⟩
      exact (mem_filter.mp hx).2
    apply le_trans (Submodule.finrank_mono hle)
    rw [finrank_span_eq_card (mem_tuples.mp hw).2, Fintype.card_fin]

end CST2.Greedy
#print axioms CST2.Greedy.mem_tuples
#print axioms CST2.Greedy.prepend
#print axioms CST2.Greedy.grow
#print axioms CST2.Greedy.nonzero
#print axioms CST2.Greedy.select
