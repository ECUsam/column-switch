import PairBounds

/-! Block head, Appendix D. The certificate after layer one needs
only an expectation bound. Each subsequent step adds fresh independent
slopes with the old matrix reused. The witness test counts an entire
orbit of nonzero scalar multiples. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.BlockMoment
open PairJensen PairBounds PairCondition PairMoment PairSlope
set_option maxHeartbeats 550000
set_option maxRecDepth 7600

def cap (c r B : ℚ) : ℕ → ℚ
  | 0 => B
  | i+1 => c ^ (2^(i+1)) * r * cap c r B i ^ 2

theorem fifth (c r B : ℚ) (hr : 1 ≤ r) : cap c r B 5 ≤ (r * c^5 * B)^32 := by
  have h : cap c r B 5 = (c^80 * r^15 * B^16)^2 * r := by
    simp only [cap]
    ring
  have hp : 0 ≤ cap c r B 5 := h.symm ▸
    mul_nonneg (sq_nonneg _) (zero_le_one.trans hr)
  calc
    _ ≤ r * cap c r B 5 := le_mul_of_one_le_left hp hr
    _ = _ := by rw [h]; ring

variable {Ω F M J : Type} [Fintype Ω] [Field F] [Fintype F] [Fintype J] [AddCommGroup M]
    [Module F M] [Fintype M] {w B : ℚ} {a i : ℕ}
    (C : Ω → M →ₗ[F] (J → F))

structure Bound (C : Ω → M →ₗ[F] (J → F)) (w B : ℚ) (a i : ℕ) : Prop where
  length : Fintype.card J = a * 2^(i+1)
  control : Control i (fun x => total w (C x))
    (cap (factor F w ^ a) (ratio F) B i)

theorem seed [Nonempty Ω] (hw : 1 ≤ w) (hl : Fintype.card J = a*2)
    (hm : mean (fun x => total w (C x)) ≤ B) : Bound C w B a 0 :=
  ⟨hl,initial (Z := fun x => total w (C x)) (B := B) (fun x => positive hw (C x)) hm⟩

theorem step (hw : 1 ≤ w) (h : Bound C w B a i) :
    Bound (PairCondition.next C) w B a (i+1) := by
  refine ⟨PairCondition.length h.length,?_⟩
  have e := PairBounds.push (i := i) (B := cap (factor F w ^ a) (ratio F) B i) C hw h.control
  rw [h.length,pow_mul] at e
  exact e

def violates (z : ℕ) (x : Ω) : Prop :=
  ∃ m : M, m ≠ 0 ∧ z ≤ (univ.filter (fun j => C x m j = 0)).card

omit [Fintype Ω] in
theorem orbit_hit (hw : 1 ≤ w) (z : ℕ) (x : Ω) (h : violates C z x) :
    ((Fintype.card F:ℚ)-1) * w^z ≤ total w (C x) := by
  obtain ⟨m,hm,hz⟩ := h
  have hq : 1 < (Fintype.card F:ℚ) := by exact_mod_cast Fintype.one_lt_card (α:=F)
  refine le_trans ?_ (orbit (C x) hw hm)
  rw [by_count]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw hz) (sub_nonneg.mpr hq.le)

theorem failure (hw : 1 ≤ w) (h : Bound C w B a 5) (z : ℕ) :
    (((Fintype.card F:ℚ)-1) * w^z) * mean (Filtration.ind (violates C z)) ^ 32 ≤
      (ratio F * (factor F w ^ a)^5 * B)^32 := by
  have hq : 1 < (Fintype.card F:ℚ) := by exact_mod_cast Fintype.one_lt_card (α:=F)
  exact (PairBounds.markov h.control (fun x => positive hw (C x)) (violates C z)
    (mul_nonneg (sub_nonneg.mpr hq.le) (pow_nonneg (zero_le_one.trans hw) _))
    (orbit_hit C hw z)).trans (fifth _ _ _ (ratio_one F))

theorem block (hw : 1 ≤ w) (h : Bound C w B 4096 5)
    (test : ((2:ℚ)^165 * (ratio F * (factor F w ^ 4096)^5 * B))^32 <
      ((Fintype.card F:ℚ)-1) * w^36930) :
    mean (Filtration.ind (violates C 36930)) < 1 / (2:ℚ)^165 := by
  let d := (2:ℚ)^165
  have hd : 0 < d := pow_pos (by norm_num) _
  have hq : 1 < (Fintype.card F:ℚ) := by exact_mod_cast Fintype.one_lt_card (α:=F)
  have hc := mul_pos (sub_pos.mpr hq) (pow_pos (zero_lt_one.trans_le hw) 36930)
  by_contra hn
  have hm := (div_le_iff₀ hd).mp (le_of_not_gt hn)
  have hp := pow_le_pow_left₀ zero_le_one hm 32
  rw [one_pow,mul_pow] at hp
  rw [mul_pow] at test
  apply (not_le.mpr test)
  exact (le_mul_of_one_le_right hc.le hp).trans (by
    rw [← mul_assoc,mul_comm _ (d^32)]
    exact mul_le_mul_of_nonneg_left (failure C hw h 36930) (pow_nonneg hd.le _))

end CST2.BlockMoment
#print axioms CST2.BlockMoment.fifth
#print axioms CST2.BlockMoment.seed
#print axioms CST2.BlockMoment.step
#print axioms CST2.BlockMoment.orbit_hit
#print axioms CST2.BlockMoment.failure
#print axioms CST2.BlockMoment.block
