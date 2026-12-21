import Filtration
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Appendix B.3. A path is indexed by first uses, in log order. Known post-gate
keys have both the challenge and the work value available. A fresh key with
an unknown value is charged by the separate guessing estimate. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.GateMatch
set_option maxHeartbeats 900000

/-- Every slot has a digest-sized label. At gate draws it is the challenge,
and at work draws it is the first digest-sized block of the input.
At other slots it is arbitrary, never included as a target. -/
structure Path (t H C : ℕ) where
  keys : Finset (Fin t)
  gates : Finset (Fin t)
  work : Finset (Fin t)
  gateKey : gates ⊆ keys
  disjoint : Disjoint gates work
  label : Fin t → Fin C
  nonce : Fin t → Fin H
  low : Fin t → Fin H
  g : Fin t → ℕ
  η : Fin t → ℚ
  known : Finset (Fin t)
  post : known ⊆ keys
  owner : Fin t → Fin t
  ticket : Fin t → Fin t
  issued : ∀ i ∈ known, owner i ∈ gates ∧ ticket i ∈ work ∧
    label (owner i) = label (ticket i) ∧ (low (ticket i)).val < g (owner i)
  /-- A prefix, nonce and deterministic work value specify just one fresh key. -/
  fresh : Set.InjOn (fun i => (owner i, nonce (ticket i))) ↑known

variable {t H C : ℕ} (p : Path t H C)

def targets (i : Fin t) : Finset (Fin C) :=
  (((p.gates ∪ p.work).filter fun j => j < i).image p.label)

def irregular : Finset (Fin t) :=
  p.gates.filter fun i => p.label i ∈ targets p i

def eligible (w : Fin t) : Finset (Fin t) :=
  p.gates.filter fun i => i < w ∧ p.label i = p.label w ∧ i ∉ irregular p

/-- No extra size factor from counting two kinds of earlier target. -/
theorem targets_le (i : Fin t) : (targets p i).card ≤ t := by
  apply card_image_le.trans
  exact (card_le_univ _).trans (Fintype.card_fin t).le

theorem earlier {i j : Fin t} (h : i ∈ p.gates ∪ p.work)
    (e : p.label i = p.label j) (n : j ∉ irregular p) (hj : j ∈ p.gates) : j ≤ i := by
  by_contra! ht
  exact n (mem_filter.mpr ⟨hj,mem_image.mpr ⟨i,mem_filter.mpr ⟨h,ht⟩,e⟩⟩)

theorem unique_regular {i j : Fin t} (hi : i ∈ p.gates) (hj : j ∈ p.gates)
    (ni : i ∉ irregular p) (nj : j ∉ irregular p) (he : p.label i = p.label j) : i = j :=
  le_antisymm (earlier p (mem_union_left _ hj) he.symm ni hi)
    (earlier p (mem_union_left _ hi) he nj hj)

theorem eligible_unique {w i j : Fin t} (hi : i ∈ eligible p w) (hj : j ∈ eligible p w) :
    i = j := by
  obtain ⟨gi,_,ei,ni⟩ := mem_filter.mp hi
  obtain ⟨gj,_,ej,nj⟩ := mem_filter.mp hj
  exact unique_regular p gi gj ni nj (ei.trans ej.symm)

theorem assigned {i : Fin t} (hi : i ∈ p.known) (h : p.owner i ∉ irregular p) :
    p.owner i ∈ eligible p (p.ticket i) := by
  obtain ⟨hg,hw,e,_⟩ := p.issued i hi
  have neq : p.owner i ≠ p.ticket i := by
    intro he
    exact disjoint_left.mp p.disjoint hg (he.symm ▸ hw)
  exact mem_filter.mpr ⟨hg,lt_of_le_of_ne (earlier p (mem_union_right _ hw) e.symm h hg)
    neq,e,h⟩

/-- Even if many nonce trials succeed, a work input pays at most once. -/
theorem inject_regular :
    Set.InjOn p.ticket ↑(p.known.filter fun i => p.owner i ∉ irregular p) := by
  intro i hi j hj h
  obtain ⟨hi,ni⟩ := mem_filter.mp hi
  obtain ⟨hj,nj⟩ := mem_filter.mp hj
  have eq := eligible_unique p (assigned p hi ni) (h.symm ▸ assigned p hj nj)
  exact p.fresh hi hj (Prod.ext eq (congrArg p.nonce h))

theorem irregular_count :
    (p.known.filter fun i => p.owner i ∈ irregular p).card ≤ (irregular p).card * H := by
  have h := card_le_card_of_injOn (fun i => (p.owner i,p.nonce (p.ticket i)))
    (s := p.known.filter fun i => p.owner i ∈ irregular p)
    (t := (irregular p) ×ˢ (univ : Finset (Fin H)))
    (fun _ hi => mem_product.mpr ⟨(mem_filter.mp hi).2,mem_univ _⟩)
    (fun _ hi _ hj e => p.fresh (mem_filter.mp hi).1 (mem_filter.mp hj).1 e)
  simpa only [card_product,card_univ,Fintype.card_fin] using h

def reward (w : Fin t) : ℚ :=
  ∑ i ∈ eligible p w, if (p.low w).val < p.g i then p.η i else 0

theorem reward_eq {w i : Fin t} (hi : i ∈ eligible p w) :
    reward p w = if (p.low w).val < p.g i then p.η i else 0 := by
  unfold reward
  exact sum_eq_single_of_mem i hi (fun j hj h => (h (eligible_unique p hj hi)).elim)

theorem known_cost (ξ : ℚ) (hξ : 0 ≤ ξ)
    (hη : ∀ i ∈ p.gates, 0 ≤ p.η i ∧ p.η i ≤ ξ) :
    (∑ i ∈ p.known, p.η (p.owner i)) ≤
      (∑ w ∈ p.work, reward p w) + ξ * H * (irregular p).card := by
  rw [← sum_filter_add_sum_filter_not p.known (fun i => p.owner i ∈ irregular p), add_comm]
  apply add_le_add
  · let J := p.known.filter fun i => p.owner i ∉ irregular p
    calc
      _ = ∑ w ∈ J.image p.ticket, reward p w := by
        rw [sum_image (inject_regular p)]
        apply sum_congr rfl
        intro i hi
        obtain ⟨hk,hn⟩ := mem_filter.mp hi
        rw [reward_eq p (assigned p hk hn), ite_eq_left (p.issued i hk).2.2.2]
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro w hw
          obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
          exact (p.issued i (mem_filter.mp hi).1).2.1
        · intro w _ _
          unfold reward
          apply sum_nonneg
          intro i hi
          split
          · exact (hη i (mem_filter.mp hi).1).1
          · exact le_rfl
  · let J := p.known.filter fun i => p.owner i ∈ irregular p
    calc
      _ ≤ ∑ _i ∈ J, ξ :=
        sum_le_sum fun i hi => (hη _ (p.issued i (mem_filter.mp hi).1).1).2
      _ = ξ * J.card := by rw [sum_const,nsmul_eq_mul,mul_comm]
      _ ≤ ξ * ((irregular p).card * (H : ℚ)) := by
        apply mul_le_mul_of_nonneg_left _ hξ
        rw [← Nat.cast_mul]
        exact Nat.cast_le.mpr (irregular_count p)
      _ = _ := by rw [mul_comm ((irregular p).card : ℚ), mul_assoc]

end CST2.GateMatch

#print axioms CST2.GateMatch.targets_le
#print axioms CST2.GateMatch.earlier
#print axioms CST2.GateMatch.unique_regular
#print axioms CST2.GateMatch.eligible_unique
#print axioms CST2.GateMatch.assigned
#print axioms CST2.GateMatch.inject_regular
#print axioms CST2.GateMatch.irregular_count
#print axioms CST2.GateMatch.reward_eq
#print axioms CST2.GateMatch.known_cost
