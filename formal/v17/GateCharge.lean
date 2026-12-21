import GateMatch
import Mathlib.Tactic.Ring

/-! Appendix B.3. Costs on a finite sample space with one pre-answer
history per charged slot. Histories need not agree with protocol order.
A missing slot has zero cost. Only the law of each fresh draw on the
corresponding fiber is required, not independence across failures. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.GateCharge
open Filtration GateMatch
set_option maxHeartbeats 1300000

variable {Ω : Type} [Fintype Ω] {t H C : ℕ} {α β ξ : ℚ}

theorem avg_sum {I : Type} (R : Setoid Ω) (s : Finset I) (f : I → Ω → ℚ) (x : Ω) :
    avg R (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, avg R (f i) x := by
  unfold avg
  rw [sum_comm, sum_div]

omit [Fintype Ω] in
theorem indicator_union {I : Type} (s : Finset I) (P : I → Ω → Prop) (A : Ω → Prop)
    (y : Ω) (h : A y → ∃ i ∈ s, P i y) : ind A y ≤ ∑ i ∈ s, ind (P i) y := by
  have hn : ∀ i : I, 0 ≤ ind (P i) y := by
    intro i
    unfold ind
    split <;> simp
  by_cases ha : A y
  · obtain ⟨i,hi,hp⟩ := h ha
    have hb := single_le_sum (f := fun i => ind (P i) y) (fun i _ => hn i) hi
    simpa only [ind,ite_eq_left ha,ite_eq_left hp] using hb
  · unfold ind
    rw [ite_eq_right ha]
    exact sum_nonneg fun i _ => hn i

/-- A digest or low word with fresh atom masses at most 1/B matches
an adaptive set fixed at the history with probability at most |s|/B. -/
theorem hit {I : Type} (R : Setoid Ω) (x : Ω) (s : Finset I)
    (f : Ω → I) (B : ℕ) (u : ∀ i, avg R (ind (fun y => f y = i)) x ≤ 1 / B) :
    avg R (ind (fun y => f y ∈ s)) x ≤ (s.card : ℚ) / B := by
  calc
    _ ≤ avg R (fun y => ∑ i ∈ s, ind (fun z => f z = i) y) x := by
      exact avg_mono fun y _ => indicator_union s (fun i z => f z = i)
        (fun z => f z ∈ s) y (fun hy => ⟨f y,hy,rfl⟩)
    _ = ∑ i ∈ s, avg R (ind (fun z => f z = i)) x :=
      avg_sum R s (fun i => ind (fun z => f z = i)) x
    _ ≤ ∑ _i ∈ s, (1:ℚ) / B := sum_le_sum fun i _ => u i
    _ = _ := by rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]

/-- Expose the first unknown full digest privately, refining the
pre-answer history. The post-key local bound is available on each
completion with the guessed value. It may depend on this completion. -/
def Guess (R : Setoid Ω) (x : Ω) (A : Ω → Prop) (C : ℕ) (ξ : ℚ) : Prop :=
  ∃ (S : Setoid Ω) (v : Ω → Fin C) (d : Fin C), S ≤ R ∧
    (∀ y z, S.r y z → v y = v z) ∧
    avg R (ind (fun y => v y = d)) x ≤ 1 / C ∧
    (∀ y, R.r x y → A y → v y = d) ∧
    (∀ y, R.r x y → v y = d → avg S (ind A) y ≤ ξ)

theorem unknown {R : Setoid Ω} {x : Ω} {A : Ω → Prop}
    (h : Guess R x A C ξ) (hx : 0 ≤ ξ) : avg R (ind A) x ≤ ξ / C := by
  obtain ⟨S,v,d,hs,fixv,hv,hA,hh⟩ := h
  calc
    _ = avg R (avg S (ind A)) x := (avg_tower hs _ x).symm
    _ ≤ avg R (fun y => ξ * ind (fun z => v z = d) y) x := by
      apply avg_mono
      intro y hy
      by_cases hm : v y = d
      · simpa only [ind,ite_eq_left hm,mul_one] using hh y hy hm
      · simp only [ind,ite_eq_right hm,mul_zero]
        refine le_trans ?_ (avg_const S 0 y).le
        apply avg_mono
        intro z hz
        have hn : ¬ A z := fun ha => hm ((fixv y z hz).trans
          (hA z (R.trans' hy (hs hz)) ha))
        simp [ind,hn]
    _ ≤ _ := by
      rw [avg_mul]
      simpa only [← mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left hv hx

/-- Input to the charging theorem. 'uniformLabel' is a fresh full
challenge draw. 'uniformLow' is the fresh low word of the work digest.
The two 'before' fields say, respectively, that a challenge's previous
targets and a trial's eligible prefixes are fixed before its answer.
The local post-key input is supplied before observing any later choices. -/
structure Log (Ω : Type) [Fintype Ω] (t H C : ℕ) (α β ξ : ℚ) where
  path : Ω → GateMatch.Path t H C
  hist : Fin t → Setoid Ω
  fail : Fin t → Ω → Prop
  hα : 0 ≤ α
  hβ : 0 ≤ β
  hξ : 0 ≤ ξ
  fees : ∀ x i, i ∈ (path x).gates →
    (0 ≤ (path x).η i ∧ (path x).η i ≤ ξ) ∧
    (path x).η i * ((path x).g i : ℚ) / H ≤ α
  beforeGate : ∀ i x y, (hist i).r x y →
    (i ∈ (path x).gates ↔ i ∈ (path y).gates) ∧
    targets (path x) i = targets (path y) i
  beforeWork : ∀ i x y, (hist i).r x y →
    (i ∈ (path x).work ↔ i ∈ (path y).work) ∧
    (i ∈ (path x).work → eligible (path x) i = eligible (path y) i ∧
      ∀ j ∈ eligible (path x) i, (path x).η j = (path y).η j ∧ (path x).g j = (path y).g j)
  uniformLabel : ∀ i x, i ∈ (path x).gates → ∀ d,
    avg (hist i) (ind fun y => (path y).label i = d) x ≤ 1 / C
  uniformLow : ∀ i x, i ∈ (path x).work → ∀ d : ℕ,
    avg (hist i) (ind fun y => ((path y).low i).val = d) x ≤ 1 / H
  inactive : ∀ i x, i ∉ (path x).keys → ∀ y, (hist i).r x y → ¬ fail i y
  postKey : ∀ i x, i ∈ (path x).known →
    avg (hist i) (ind (fail i)) x ≤ (path x).η ((path x).owner i)
  otherKey : ∀ i x, i ∈ (path x).keys → i ∉ (path x).known →
    avg (hist i) (ind (fail i)) x ≤ β ∨ Guess (hist i) x (fail i) C ξ

variable (L : Log Ω t H C α β ξ)

theorem irregular_step (i : Fin t) (x : Ω) :
    avg (L.hist i) (ind (fun y => i ∈ irregular (L.path y))) x ≤
      if i ∈ (L.path x).keys then (t:ℚ) / C else 0 := by
  by_cases hg : i ∈ (L.path x).gates
  · rw [ite_eq_left ((L.path x).gateKey hg)]
    refine le_trans ?_ ((hit (L.hist i) x (targets (L.path x) i)
      (fun y => (L.path y).label i) C (L.uniformLabel i x hg)).trans
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr (targets_le _ _)) (Nat.cast_nonneg _)))
    apply avg_mono
    intro y hy
    have h := L.beforeGate i x y hy
    simp only [ind,irregular,mem_filter,h.1.mp hg,true_and,h.2,le_refl]
  · have hn : (0:ℚ) ≤ if i ∈ (L.path x).keys then (t:ℚ) / C else 0 := by
      split
      · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      · exact le_rfl
    refine le_trans ?_ hn
    rw [← avg_const (L.hist i) 0 x]
    apply avg_mono
    intro y hy
    have h : i ∉ (L.path y).gates := mt (L.beforeGate i x y hy).1.mpr hg
    simp [ind,irregular,h]

def paid (i : Fin t) (x : Ω) : ℚ :=
  if i ∈ (L.path x).work then reward (L.path x) i else 0

theorem work_step (i : Fin t) (x : Ω) :
    avg (L.hist i) (paid L i) x ≤ if i ∈ (L.path x).work then α else 0 := by
  by_cases hw : i ∈ (L.path x).work
  · rw [ite_eq_left hw]
    by_cases he : (eligible (L.path x) i).Nonempty
    · obtain ⟨j,hj⟩ := he
      have fee := L.fees x j (mem_filter.mp hj).1
      have h := hit (L.hist i) x (range ((L.path x).g j))
        (fun y => ((L.path y).low i).val) H (L.uniformLow i x hw)
      rw [card_range] at h
      apply le_trans _ fee.2
      rw [mul_div_assoc]
      apply le_trans _ (mul_le_mul_of_nonneg_left h fee.1.1)
      rw [← avg_mul]
      apply avg_mono
      intro y hy
      have hv := L.beforeWork i x y hy
      obtain ⟨ha,hb⟩ := (hv.2 hw).2 j hj
      have h' : j ∈ eligible (L.path y) i := (hv.2 hw).1 ▸ hj
      simp only [paid,ite_eq_left (hv.1.mp hw),reward_eq _ h',ind,mem_range,ha,hb]
      split <;> simp
    · refine le_trans ?_ L.hα
      rw [← avg_const (L.hist i) 0 x]
      apply avg_mono
      intro y hy
      have h := (L.beforeWork i x y hy).2 hw
      simp [paid,reward,← h.1,not_nonempty_iff_eq_empty.mp he]
  · rw [ite_eq_right hw,← avg_const (L.hist i) 0 x]
    apply avg_mono
    intro y hy
    simp [paid,mt (L.beforeWork i x y hy).1.mpr hw]

/-- Each slot can have a different pre-answer history. Charge it
by averaging over that history and then summing, including zero slots. -/
theorem tower (R : Fin t → Setoid Ω) (a : Fin t → Ω → ℚ) (x : Ω) :
    avg ⊤ (fun y => ∑ i, a i y) x =
      avg ⊤ (fun y => ∑ i, avg (R i) (a i) y) x := by
  rw [avg_sum, avg_sum ⊤ univ (fun i => avg (R i) (a i))]
  exact sum_congr rfl fun i _ => (avg_tower (show R i ≤ ⊤ from le_top) (a i) x).symm

theorem by_card (s : Finset (Fin t)) (v : ℚ) :
    (∑ i, if i ∈ s then v else 0) = v * s.card := by
  rw [← sum_filter,show univ.filter (fun i => i ∈ s) = s by ext; simp,
    sum_const,nsmul_eq_mul,mul_comm]

theorem irregular_mean (x : Ω) :
    avg ⊤ (fun y => ((irregular (L.path y)).card : ℚ)) x ≤
    avg ⊤ (fun y => (t:ℚ) / C * (L.path y).keys.card) x := by
  let a := fun i => ind (fun y => i ∈ irregular (L.path y))
  have ee (y : Ω) : ((irregular (L.path y)).card : ℚ) = ∑ i, a i y := by
    have cc := (by_card (irregular (L.path y)) 1).symm
    rw [one_mul] at cc
    refine cc.trans (sum_congr rfl ?_)
    intro i _
    by_cases hi : i ∈ irregular (L.path y) <;> simp [a,ind,hi]
  simp_rw [ee]
  rw [tower L.hist a x]
  apply avg_mono
  intro y _
  rw [← by_card]
  exact sum_le_sum fun i _ => irregular_step L i y

theorem work_mean (x : Ω) :
    avg ⊤ (fun y => ∑ i ∈ (L.path y).work, reward (L.path y) i) x ≤
    avg ⊤ (fun y => α * (L.path y).work.card) x := by
  have ee (y : Ω) : (∑ i ∈ (L.path y).work, reward (L.path y) i) =
      ∑ i, paid L i y := by
    simp only [paid, ← sum_filter]
    rw [show univ.filter (fun i => i ∈ (L.path y).work) = (L.path y).work by ext; simp]
  simp_rw [ee]
  rw [tower L.hist (paid L) x]
  apply avg_mono
  intro y _
  rw [← by_card]
  exact sum_le_sum fun i _ => work_step L i y

/-- Per path, the sum of local conditional costs is dominated by a
charge on work inputs, a charge on irregular challenges and a uniform
charge on fresh stream keys. No independence among these fees is used. -/
theorem costs (x : Ω) :
    (∑ i, avg (L.hist i) (ind (L.fail i)) x) ≤
      (∑ w ∈ (L.path x).work, reward (L.path x) w) +
        ξ * H * (irregular (L.path x)).card + (β + ξ / C) * (L.path x).keys.card := by
  let p := L.path x
  let k := fun i => if i ∈ p.known then p.η (p.owner i) else 0
  let b := fun i => if i ∈ p.keys then β + ξ / C else 0
  have hb := div_nonneg L.hξ (Nat.cast_nonneg C)
  have zero : 0 ≤ β + ξ / C := add_nonneg L.hβ hb
  have each (i : Fin t) : avg (L.hist i) (ind (L.fail i)) x ≤ k i + b i := by
    by_cases hi : i ∈ p.known
    · have h := p.post hi
      simp only [k,b,ite_eq_left hi,ite_eq_left h]
      exact (L.postKey i x hi).trans (le_add_of_nonneg_right zero)
    · simp only [k,ite_eq_right hi,zero_add]
      by_cases hk : i ∈ p.keys
      · simp only [b,ite_eq_left hk]
        rcases L.otherKey i x hk hi with h|h
        · exact h.trans (le_add_of_nonneg_right hb)
        · exact (unknown h L.hξ).trans (le_add_of_nonneg_left L.hβ)
      · simp only [b,ite_eq_right hk]
        refine le_trans ?_ (avg_const (L.hist i) 0 x).le
        apply avg_mono
        intro y hy
        simp [ind,L.inactive i x hk y hy]
  refine le_trans (sum_le_sum (fun i _ => each i)) ?_
  rw [sum_add_distrib]
  apply add_le_add
  · unfold k
    rw [← sum_filter,show univ.filter (fun i => i ∈ p.known) = p.known by ext; simp]
    exact known_cost p ξ L.hξ (fun i hi => (L.fees x i hi).1)
  · exact (by_card p.keys (β + ξ / C)).le

/-- Appendix B.3. Equation (gate-charge) with D and N the numbers of fresh
work inputs and stream keys. The sum includes guessed and irregular keys. -/
theorem bound (x : Ω) :
    avg ⊤ (ind (fun y => ∃ i, L.fail i y)) x ≤
      avg ⊤ (fun w => α * (L.path w).work.card +
        (β + ξ * (1 + (H:ℚ)*t) / C) * (L.path w).keys.card) x := by
  let f := fun i => ind (L.fail i)
  calc
    _ ≤ avg ⊤ (fun y => ∑ i, f i y) x := by
      apply avg_mono
      intro y _
      exact indicator_union univ L.fail _ y (fun h => by simpa using h)
    _ = _ := tower L.hist f x
    _ ≤ avg ⊤ (fun y => (∑ i ∈ (L.path y).work, reward (L.path y) i) +
        ξ * H * (irregular (L.path y)).card + (β + ξ / C) * (L.path y).keys.card) x :=
      avg_mono fun y _ => costs L y
    _ ≤ avg ⊤ (fun y => α * (L.path y).work.card +
        ξ * H * ((t:ℚ) / C * (L.path y).keys.card) +
        (β + ξ / C) * (L.path y).keys.card) x := by
      rw [avg_add,avg_add,avg_add ⊤ (fun y => α * (L.path y).work.card +
          ξ * H * ((t:ℚ) / C * (L.path y).keys.card)),avg_add ⊤
            (fun y => α * (L.path y).work.card)]
      apply add_le_add _ le_rfl
      apply add_le_add (work_mean L x)
      rw [avg_mul,avg_mul]
      exact mul_le_mul_of_nonneg_left (irregular_mean L x)
        (mul_nonneg L.hξ (Nat.cast_nonneg _))
    _ = _ := by
      congr 1
      funext w
      ring


end CST2.GateCharge

#print axioms CST2.GateCharge.avg_sum
#print axioms CST2.GateCharge.indicator_union
#print axioms CST2.GateCharge.hit
#print axioms CST2.GateCharge.unknown
#print axioms CST2.GateCharge.irregular_step
#print axioms CST2.GateCharge.work_step
#print axioms CST2.GateCharge.tower
#print axioms CST2.GateCharge.by_card
#print axioms CST2.GateCharge.irregular_mean
#print axioms CST2.GateCharge.work_mean
#print axioms CST2.GateCharge.costs
#print axioms CST2.GateCharge.bound
