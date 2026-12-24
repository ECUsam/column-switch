import JointCoupling
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-!
Ideal permutation cells in either direction. A transcript exposes a partial
graph. In the inverse view use the inverse permutation and reverse the edges.
All other coins remain in the cell. The true law of a fresh answer is proved
by transposing two unused output points, without a transcript probability
assumption. The last lemma constructs the charged fork used by transfer.
-/
open Finset
open scoped Classical
noncomputable section
namespace RationalSwitch.Joint

variable {X Y Z A : Type}

def Flat (s : Finset X) (a : X → A) (allowed : Finset A) : Prop :=
  ∀ i, wt s a i = if i ∈ allowed then 1 / (allowed.card : ℚ) else 0

/-- A support and equal fibre counts suffice to recover the exact local law. -/
theorem flat_of_symmetric {s : Finset X} {a : X → A} {allowed : Finset A}
    (hs : s.Nonempty) (maps : ∀ x ∈ s, a x ∈ allowed)
    (symm : ∀ i ∈ allowed, ∀ j ∈ allowed, (fibre s a i).card ≤ (fibre s a j).card) :
    Flat s a allowed := by
  intro i
  by_cases hi : i ∈ allowed
  · have h : s.card = allowed.card * (fibre s a i).card := by
      have hmap : Set.MapsTo a s allowed := fun x hx => maps x hx
      rw [card_eq_sum_card_fiberwise hmap]
      calc
        _ = ∑ _ ∈ allowed, (fibre s a i).card := sum_congr rfl fun j hj =>
          le_antisymm (symm j hj i hi) (symm i hi j hj)
        _ = _ := by simp
    have hp : (0 : ℚ) < allowed.card := Nat.cast_pos.mpr (card_pos.mpr ⟨i, hi⟩)
    rw [ite_eq_left hi, wt,
      div_eq_div_iff (Nat.cast_pos.mpr (card_pos.mpr hs) : (0 : ℚ) < _).ne' hp.ne',
      h, Nat.cast_mul, one_mul, mul_comm]
  · rw [ite_eq_right hi]
    apply wt_zero
    rintro ⟨x, hx⟩
    obtain ⟨hx, eq⟩ := mem_filter.mp hx
    exact hi (eq ▸ maps x hx)

def inverseView (A : Type) : Equiv.Perm (Equiv.Perm A) where
  toFun π := π.symm
  invFun π := π.symm
  left_inv _ := rfl
  right_inv _ := rfl

theorem graphFlat [Fintype A] (v : X ≃ Equiv.Perm A × Z)
    {s : Finset X} (hs : s.Nonempty) (other : Set Z) (g : Finset (A × A))
    (log : ∀ x, x ∈ s ↔ (v x).2 ∈ other ∧ ∀ e ∈ g, (v x).1 e.1 = e.2)
    {z : A} (fresh : z ∉ g.image Prod.fst) :
    Flat s (fun x => (v x).1 z) (univ \ g.image Prod.snd) := by
  apply flat_of_symmetric hs
  · intro x hx
    refine mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩
    obtain ⟨e, he, eq⟩ := mem_image.mp h
    exact fresh (mem_image.mpr ⟨e, he, (v x).1.injective (((log x).mp hx).2 e he |>.trans eq)⟩)
  · intro i hi j hj
    let f := fun x => v.symm ((v x).1.trans (Equiv.swap i j), (v x).2)
    apply card_le_card_of_injOn f
    · intro x hx
      obtain ⟨hx, eq⟩ := mem_filter.mp hx
      obtain ⟨coins, edges⟩ := (log x).mp hx
      apply mem_filter.mpr
      simp only [f, log, Equiv.apply_symm_apply, Equiv.trans_apply, eq, Equiv.swap_apply_left,
        coins, true_and, and_true]
      intro e he
      have used : e.2 ∈ g.image Prod.snd := mem_image_of_mem _ he
      rw [edges e he]
      exact Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem used (mem_sdiff.mp hi).2)
        (ne_of_mem_of_not_mem used (mem_sdiff.mp hj).2)
    · intro x _ y _ he
      have hv := v.symm.injective he
      apply v.injective
      refine Prod.ext (Equiv.ext fun t => (Equiv.swap i j).injective ?_) (Prod.mk.inj hv).2
      exact congrArg (fun pair : Equiv.Perm A × Z => pair.1 t) hv

variable {R C : Type} [Fintype R] [Fintype C]

/-- For a reachable forward answer or an inverse answer, the simulator
draws a rate and then chooses among the surviving capacities in that row.
The inverse case has the same surviving row at every rate. -/
def row (available : Finset (R × C)) (blocked : Finset C) (r : R) : Finset C :=
  univ.filter fun c => (r, c) ∈ available ∧ c ∉ blocked

def RowLaw (u : Finset Y) (b : Y → R × C)
    (available : Finset (R × C)) (blocked : Finset C) : Prop :=
  ∀ r c, c ∈ row available blocked r →
    wt u b (r, c) = 1 / ((Fintype.card R : ℚ) * (row available blocked r).card)

/-- Conditional rate and capacity counts imply the joint branch law. -/
theorem rowLaw_of_flat {u : Finset Y} {b : Y → R × C}
    {available : Finset (R × C)} {blocked : Finset C}
    (rate : Flat u (fun y => (b y).1) univ)
    (cap : ∀ r, Flat (fibre u (fun y => (b y).1) r)
      (fun y => (b y).2) (row available blocked r)) : RowLaw u b available blocked := by
  intro r c hc
  have eq : fibre u b (r, c) = fibre (fibre u (fun y => (b y).1) r) (fun y => (b y).2) c := by
    ext y
    simp only [fibre, mem_filter, Prod.ext_iff, and_assoc]
  have er := rate r
  rw [ite_eq_left (mem_univ _), card_univ] at er
  have ec := cap r c
  rw [ite_eq_left hc] at ec
  let v := fibre u (fun y => (b y).1) r
  have pos : v.Nonempty := by
    by_contra hn
    rw [wt_zero hn] at er
    have : Nonempty R := ⟨r⟩
    have hp : (0 : ℚ) < Fintype.card R := Nat.cast_pos.mpr Fintype.card_pos
    exact (one_div_pos.mpr hp).ne er
  have hv : (0 : ℚ) < v.card := Nat.cast_pos.mpr (card_pos.mpr pos)
  rw [← one_mul (1 : ℚ), ← div_mul_div_comm, ← er, ← ec]
  unfold wt
  rw [eq, div_mul_div_comm, mul_comm (u.card : ℚ), mul_div_mul_left _ _ hv.ne']

variable {s : Finset X} {u : Finset Y} {a : X → R × C} {b : Y → R × C}
    {available : Finset (R × C)} {blocked : Finset C} {k d : ℚ}

/-- A surviving simulator answer has at least its true conditional mass.
The size hypothesis k ≤ V suffices, where k entries were already exposed. -/
theorem dominates (trueLaw : Flat s a available) (simLaw : RowLaw u b available blocked)
    (size : (available.card : ℚ) = (Fintype.card R : ℚ) * Fintype.card C - k)
    (small : k ≤ Fintype.card R) (busy : blocked.Nonempty) :
    ∀ z ∉ ((univ : Finset R) ×ˢ blocked), wt s a z ≤ wt u b z := by
  rintro ⟨r, c⟩ hz
  rw [trueLaw]
  by_cases ha : (r, c) ∈ available
  · have hr : c ∈ row available blocked r :=
      mem_filter.mpr ⟨mem_univ _, ha, fun h => hz (mem_product.mpr ⟨mem_univ _, h⟩)⟩
    rw [ite_eq_left ha, simLaw r c hr]
    have hpos : (0 : ℚ) < Fintype.card R := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨r⟩)
    have hrow : (0 : ℚ) < (row available blocked r).card :=
      Nat.cast_pos.mpr (card_pos.mpr ⟨c, hr⟩)
    apply one_div_le_one_div_of_le (mul_pos hpos hrow)
    obtain ⟨c₀, hc⟩ := busy
    have hlt : (row available blocked r).card < Fintype.card C := by
      rw [← card_univ]
      refine card_lt_card ⟨subset_univ _, fun h => ?_⟩
      exact (mem_filter.mp (h (mem_univ c₀))).2.2 hc
    have hx : ((row available blocked r).card : ℚ) + 1 ≤ Fintype.card C := by
      exact_mod_cast hlt
    rw [size]
    linarith only [small, mul_le_mul_of_nonneg_left hx hpos.le]
  · rw [ite_eq_right ha]
    exact wt_nonneg _ _ _

/-- The removed mass is at most the paper's per-edge ledger debit. -/
theorem removal (trueLaw : Flat s a available)
    (hV : (0 : ℚ) < Fintype.card R) (hC : (0 : ℚ) < Fintype.card C)
    (hd : 0 < d) (limit : (Fintype.card R : ℚ) * Fintype.card C * d ≤ available.card)
    (count : (blocked.card : ℚ) ≤ k + 1) :
    ∑ z ∈ ((univ : Finset R) ×ˢ blocked), wt s a z ≤
      (k + 1) / ((Fintype.card C : ℚ) * d) := by
  have hp := lt_of_lt_of_le (mul_pos (mul_pos hV hC) hd) limit
  have h := sum_le_card_nsmul ((univ : Finset R) ×ˢ blocked) (wt s a)
    (1 / (available.card : ℚ)) (fun z _ => by
      rw [trueLaw]
      split
      · exact le_rfl
      · exact (one_div_pos.mpr hp).le)
  rw [card_product, card_univ, nsmul_eq_mul, Nat.cast_mul, ← mul_div_assoc, mul_one] at h
  refine h.trans ?_
  rw [div_le_div_iff₀ hp (mul_pos hC hd)]
  have hk : 0 ≤ k + 1 := (Nat.cast_nonneg _).trans count
  have h1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left count hV.le) (mul_pos hC hd).le
  have h2 := mul_le_mul_of_nonneg_left limit hk
  exact h1.trans (by simpa only [mul_assoc, mul_left_comm, mul_comm] using h2)

/-- A reachable forward edge and a fresh inverse edge use the same fork.
For an unreachable forward edge use the ordinary zero-fee branch instead. -/
theorem permutationFork {L : X → ℚ} {S cost : Y → ℚ}
    (trueLaw : Flat s a available) (simLaw : RowLaw u b available blocked)
    (size : (available.card : ℚ) = (Fintype.card R : ℚ) * Fintype.card C - k)
    (small : k ≤ Fintype.card R) (busy : blocked.Nonempty)
    (count : (blocked.card : ℚ) ≤ k + 1) (hd : 0 < d)
    (limit : (Fintype.card R : ℚ) * Fintype.card C * d ≤ available.card)
    (hs : s.Nonempty)
    (budget : ∀ y ∈ u, (k+1) / ((Fintype.card C : ℚ) * d) ≤ cost y)
    (branches : ∀ z : R × C, z.2 ∉ blocked → (fibre s a z).Nonempty →
      (fibre u b z).Nonempty → Coupled L S (fibre s a z) (fibre u b z)
        (fun y => cost y - (k+1) / ((Fintype.card C : ℚ) * d))) :
    Coupled L S s u cost := by
  obtain ⟨x, _⟩ := hs
  have hV : (0 : ℚ) < Fintype.card R := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨(a x).1⟩)
  have hC : (0 : ℚ) < Fintype.card C := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨(a x).2⟩)
  refine .fork a b _ _ (removal trueLaw hV hC hd limit count)
    (dominates trueLaw simLaw size small busy) budget ?_
  exact fun z hz => branches z (fun h => hz (mem_product.mpr ⟨mem_univ _, h⟩))

/-- Relate the local denominator to the global horizon t. -/
theorem correction {V C t k : ℚ} (hv : 0 < V) (hc : 0 < C) (hk : k+1 ≤ t) :
    V * C * (1 - (t-1) / (V*C)) ≤ V*C-k := by
  rw [mul_sub, mul_one, mul_div_cancel₀ _ (mul_pos hv hc).ne']
  linarith

end RationalSwitch.Joint
