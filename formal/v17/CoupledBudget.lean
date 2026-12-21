import StreamCausal

/-! Keep the sponge correction inside the same expectation as the tree
and work costs. A separate maximization of the coupling term would not
give the claimed constant. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.CoupledBudget
open ProductAverage WorkNumbers WorkBudget StreamUnion
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

variable {Ω : Type} [Fintype Ω] [Nonempty Ω] {r : Profile} {t : ℕ}

theorem combine (bad setup merkle gate : Ω → Prop) (D M N U P : Ω → ℕ)
    (hr : r ∈ profiles) (ht : 1 ≤ t) (htK : t ≤ 2^128)
    (hn : ∀ w, N w ≤ P w) (hc : ∀ w, M w + P w + U w + D w ≤ t)
    (hs : prob setup ≤ r.setup)
    (hm : prob merkle ≤ (∑ w, tree (M w) (N w) (U w)) / Fintype.card Ω)
    (hg : prob gate ≤ (∑ w, (alpha r * D w + (beta r + b t (xi r)) * N w)) / Fintype.card Ω)
    (cover : ∀ w, bad w → setup w ∨ merkle w ∨ gate w) :
    prob bad + (∑ w, sponge t (P w)) / Fintype.card Ω <
      (875000001/1000000000)*t/K := by
  have hpos : (0:ℚ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  refine WorkNumbers.certified hr ht htK (fun _ : Ω => 1/(Fintype.card Ω : ℚ)) D M N U P
    (fun _ => div_nonneg zero_le_one hpos.le) ?_ hn hc ?_
  · rw [sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc, mul_one, div_self hpos.ne']
  · refine (add_le_add_left ((cover_three bad setup merkle gate (Classical.arbitrary Ω) cover).trans
        (add_le_add hs (add_le_add hm hg))) _).trans (le_of_eq ?_)
    rw [add_assoc, ← add_div, ← add_div, ← mul_sum, div_mul_eq_mul_div, one_mul,
      add_right_comm (∑ w, tree (M w) (N w) (U w))]
    simp only [sum_add_distrib]

variable {S B D X : Type} [DecidableEq S] [DecidableEq D] [Fintype D] [Nonempty D] [Fintype X]

theorem causal {Y : Type} (L : Log Ω t r) (A : StreamCausal.Data S B D X L)
    (decode : S → List Bool → B → Option Y) (bad setup : Ω → Prop)
    (hr : r ∈ profiles) (ht : 1 ≤ t) (htK : t ≤ 2^128) (hs : prob setup ≤ r.setup)
    (safe : ∀ w, ¬ setup w →
      (∀ s root route b v, TreeFreeze.Path (A.lines w) A.slot (A.m w) (s,[]) root route b →
        decode s route b = some v →
        TreeFreeze.frozen (A.lines w) A.slot (TreeCount.first (A.m w) (A.R w))
          (decode s route) s root route = some v) →
      (∀ i, ¬ L.fail i w) → ¬ bad w) :
    prob bad + (∑ w, sponge t (A.P w)) / Fintype.card Ω <
      (875000001/1000000000)*t/K := by
  let N := fun w => (L.path w).keys.card
  let T := StreamCausal.toTrees A
  have hm : ∀ w, T.m w ≤ t := by
    intro w
    have h := T.hc w
    omega
  have he := TreeCount.expected T.slot t T.m T.lines T.reg T.e N T.U hm T.regs T.out T.prior
  rw [T.size, show ((2^256:ℕ):ℚ) = C by decide +kernel] at he
  simp only [Nat.cast_add, Nat.cast_mul] at he
  apply combine bad setup _ _ (fun w => (L.path w).work.card) T.m N T.U T.P
    hr ht htK T.hn T.hc hs he (gates L)
  intro w hw
  by_cases su : setup w
  · exact .inl su
  by_cases g : ∃ i, L.fail i w
  · exact .inr (.inr g)
  refine .inr (.inl (TreeCount.all_paths (A.lines w) A.slot
    (TreeCount.first (A.m w) (A.R w)) decode ?_))
  by_contra h
  apply safe w su _ (fun i hi => g ⟨i,hi⟩) hw
  intro spec root route b v hp hv
  by_contra hh
  exact h ⟨spec,root,route,b,v,hp,hv,hh⟩

end CST2.CoupledBudget
#print axioms CST2.CoupledBudget.combine
#print axioms CST2.CoupledBudget.causal
