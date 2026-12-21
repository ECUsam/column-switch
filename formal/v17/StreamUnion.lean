import WorkNumbers
import TreeCount
import GateCharge

/-! Appendix B. Composition under a finite uniform independent-stream law.
Registration, gate slots and all other failure events inhabit a single
space. No conditioning on a completed accepting execution is needed. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.StreamUnion
open ProductAverage Filtration WorkBudget WorkNumbers
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000

variable {Ω : Type} [Fintype Ω] {r : Profile} {t : ℕ}

theorem prob_eq (F : Ω → Prop) (x : Ω) : prob F = avg ⊤ (ind F) x := by
  rw [avg_univ]
  unfold prob ind
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

/-- Charge setup once and take a union over the two remaining families.
The premise is an inclusion valid on every path, including off the
acceptance event. -/
theorem cover_three (bad setup merkle gate : Ω → Prop) (x : Ω)
    (h : ∀ w, bad w → setup w ∨ merkle w ∨ gate w) :
    prob bad ≤ prob setup + (prob merkle + prob gate) := by
  rw [prob_eq bad x, prob_eq setup x, prob_eq merkle x, prob_eq gate x,
    ← avg_add, ← avg_add]
  refine avg_mono ?_
  intro y _
  have sub := h y
  by_cases hb : bad y <;> by_cases hs : setup y <;> by_cases hm : merkle y <;>
    by_cases hg : gate y <;> simp [ind,hb,hs,hm,hg] at sub ⊢
  decide +kernel

variable [Nonempty Ω]

/-- The expectation bounds are kept separate up to the last step, so
the total is computed for the actual correlated query counts. -/
theorem combine (bad setup merkle gate : Ω → Prop) (D M N U P : Ω → ℕ)
    (hr : r ∈ profiles) (ht : 1 ≤ t) (htK : t ≤ 2^128)
    (hn : ∀ w, N w ≤ P w) (hc : ∀ w, M w + P w + U w + D w ≤ t)
    (hs : prob setup ≤ r.setup)
    (hm : prob merkle ≤ (∑ w, tree (M w) (N w) (U w)) / Fintype.card Ω)
    (hg : prob gate ≤ (∑ w, (alpha r * D w + (beta r + b t (xi r)) * N w)) / Fintype.card Ω)
    (cover : ∀ w, bad w → setup w ∨ merkle w ∨ gate w) :
    prob bad < (875000001/1000000000)*t/K := by
  have hpos : (0:ℚ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  refine streams hr ht htK (fun _ : Ω => 1/(Fintype.card Ω : ℚ)) D M N U P
    (fun _ => div_nonneg zero_le_one hpos.le) ?_ hn hc ?_
  · rw [sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc, mul_one, div_self hpos.ne']
  · have x := Classical.arbitrary Ω
    refine (cover_three bad setup merkle gate x cover).trans ?_
    refine (add_le_add hs (add_le_add hm hg)).trans (le_of_eq ?_)
    rw [← add_div, ← sum_add_distrib, ← mul_sum, div_mul_eq_mul_div, one_mul]

abbrev Log (Ω : Type) [Fintype Ω] (t : ℕ) (r : Profile) :=
  GateCharge.Log Ω t (2^64) (2^256) (alpha r) (beta r) (xi r)

/-- Specialization of B.3 to work challenges on 64-bit nonces
and full 256-bit work digests. -/
theorem gates (L : Log Ω t r) :
    prob (fun w => ∃ i, L.fail i w) ≤ (∑ w, (alpha r * (L.path w).work.card +
      (beta r + b t (xi r)) * (L.path w).keys.card)) / Fintype.card Ω := by
  let x := Classical.arbitrary Ω
  have h := GateCharge.bound L x
  rw [avg_univ (fun w => alpha r * (L.path w).work.card +
    (beta r + xi r * (1 + ((2^64:ℕ):ℚ) * t) / ((2^256:ℕ):ℚ)) *
      (L.path w).keys.card), show ((2^64:ℕ):ℚ) = H by decide +kernel,
      show ((2^256:ℕ):ℚ) = C by decide +kernel] at h
  rw [prob_eq _ x]
  exact h

/-- A tree log and its coupling to the same work paths. The challenge
prefix count and work input count are taken directly from the log.
The registration bound is per specification. -/
structure Trees (S B D X : Type) [DecidableEq S] [DecidableEq D] [Fintype D]
    (L : Log Ω t r) where
  slot : B → Bool → D
  m : Ω → ℕ
  lines : ∀ w, Fin (m w) → TreeFreeze.Entry S B D
  reg : Ω → S → D → ℕ
  e : ℕ → Ω ≃ X × D
  U : Ω → ℕ
  P : Ω → ℕ
  size : Fintype.card D = 2^256
  regs : ∀ w s, (TreeCount.known (reg w) s (m w)).card ≤ (L.path w).keys.card + U w
  out : ∀ w (i : Fin (m w)), (lines w i).out = (e i.val w).2
  prior : ∀ k, k < t → ∀ x u v,
    let T := fun w => TreeCount.padded (lines w) slot (reg w) k
    T ((e k).symm (x,u)) = T ((e k).symm (x,v))
  hn : ∀ w, (L.path w).keys.card ≤ P w
  hc : ∀ w, m w + P w + U w + (L.path w).work.card ≤ t

variable {S B D X : Type} [DecidableEq S] [DecidableEq D] [Fintype D] [Nonempty D] [Fintype X]

/-- Full composition from the gate law, tree restrictions and deterministic
event coverage. The finite experiment still supplies its setup certificate,
the local pre-answer laws of the gates, and the fresh digest coordinates. -/
theorem applied (L : Log Ω t r) (A : Trees S B D X L) (bad setup : Ω → Prop)
    (hr : r ∈ profiles) (ht : 1 ≤ t) (htK : t ≤ 2^128) (hs : prob setup ≤ r.setup)
    (cover : ∀ w, bad w → setup w ∨ TreeFreeze.Bad (A.lines w) A.slot (A.reg w) ∨
      ∃ i, L.fail i w) :
    prob bad < (875000001/1000000000)*t/K := by
  let N := fun w => (L.path w).keys.card
  have hm : ∀ w, A.m w ≤ t := by
    intro w
    have h := A.hc w
    omega
  have he := TreeCount.expected A.slot t A.m A.lines A.reg A.e N A.U hm A.regs A.out A.prior
  rw [A.size, show ((2^256:ℕ):ℚ) = C by decide +kernel] at he
  simp only [Nat.cast_add, Nat.cast_mul] at he
  exact combine bad setup _ _ (fun w => (L.path w).work.card) A.m N A.U A.P
    hr ht htK A.hn A.hc hs he (gates L) cover

end CST2.StreamUnion
#print axioms CST2.StreamUnion.prob_eq
#print axioms CST2.StreamUnion.cover_three
#print axioms CST2.StreamUnion.combine
#print axioms CST2.StreamUnion.gates
#print axioms CST2.StreamUnion.applied
