import CodeProject

/-! Last deterministic step of the tail entropy argument. After
minorizing the bracket and majorizing the right side one may work
entirely over rational numbers. The penalty may be included in B. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.TailScore
set_option maxHeartbeats 1600000
variable {X I : Type}

def mean (S : Finset X) (weight : X → ℕ) : ℚ :=
  (∑ x ∈ S, (weight x:ℚ)) / S.card

def check (S : Finset X) (weight : X → ℕ) (T : ℕ) : Prop :=
  ∃ (bracket : ℚ → ℚ) (B : ℚ), 0 ≤ B ∧
    (∀ w : ℚ, (T:ℚ) ≤ w → bracket T ≤ bracket w) ∧
    mean S weight * bracket (mean S weight) ≤ B ∧ B < T * bracket T

theorem below {S : Finset X} {weight : X → ℕ} {T : ℕ} (h : check S weight T) :
    mean S weight < T := by
  obtain ⟨a,B,pos,mono,score,gap⟩ := h
  by_contra! ge
  have hpos : 0 < a T := by
    by_contra! he
    exact gap.not_ge ((mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) he).trans pos)
  exact gap.not_ge ((mul_le_mul ge (mono _ ge) hpos.le
    ((Nat.cast_nonneg _).trans ge)).trans score)

theorem exclude {S : Finset X} {weight : X → ℕ} {T : ℕ} (hs : 0 < S.card)
    (h : check S weight T) (allHits : ∀ x ∈ S, T ≤ weight x) : False := by
  apply (below h).not_ge
  apply (le_div_iff₀ (Nat.cast_pos.mpr hs)).mpr
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun x hx => Nat.cast_le.mpr (allHits x hx)

def touch (hit : X → Finset I) (g : Finset X) : Finset I := g.biUnion hit

def load (hit : X → Finset I) (g : Finset X) (i : I) : ℕ :=
  (g.filter fun x => i ∈ hit x).card

variable [Fintype I] {hit : X → Finset I} {g : Finset X} {T : ℕ}

theorem count (hit : X → Finset I) (g : Finset X) :
    ∑ i, load hit g i = ∑ x ∈ g, (hit x).card := by
  simp only [load,card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← card_filter,filter_mem_eq_inter,univ_inter]

/-- A row costs one touch if occupied, plus the excess allowed by
its class dimension. The marked rows receive a further correction. -/
structure Profile (hit : X → Finset I) (g : Finset X) (a J d Z : ℕ) where
  dim : I → ℕ
  marked : Finset I
  rank : ∑ i, dim i ≤ J
  size : marked.card ≤ Z
  row : ∀ i, load hit g i ≤ (if i ∈ touch hit g then 1 else 0) +
    a * dim i + (if i ∈ marked then d else 0)

theorem threshold {a J d Z U : ℕ} (hp : Profile hit g a J d Z)
    (hh : ∀ x ∈ g, T ≤ (hit x).card) (hU : U + a*J + d*Z ≤ g.card*T) :
    U ≤ (touch hit g).card := by
  have lo : g.card*T ≤ ∑ i, load hit g i := by
    rw [count]
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using
      (sum_le_sum (s:=g) (f:=fun _ => T) (g:=fun x => (hit x).card) hh)
  have hi := sum_le_sum (s:=univ) fun i _ => hp.row i
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← card_filter,
    filter_mem_eq_inter,univ_inter,← sum_filter,filter_mem_eq_inter,
    univ_inter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm hp.marked.card] at hi
  exact Nat.le_of_add_le_add_right (Nat.le_of_add_le_add_right
    ((hU.trans (lo.trans hi)).trans (Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_left a hp.rank) _)
      (Nat.mul_le_mul_left d hp.size))))

end CST2.TailScore
#print axioms CST2.TailScore.below
#print axioms CST2.TailScore.exclude
#print axioms CST2.TailScore.count
#print axioms CST2.TailScore.threshold
