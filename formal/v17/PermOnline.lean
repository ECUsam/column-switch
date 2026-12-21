import OnlineLoss
import PermLog
import PermDraw

/-! Appendix B.4. Construct the fresh-query nodes of the online
comparison from the partial permutation log. The used sets in the
two directions are different. Every model answer of positive mass
preserves the log invariant on insertion. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.PermOnline
open OnlineLoss WorkBudget PermLog PermDraw
set_option maxHeartbeats 1800000
set_option maxRecDepth 4800

variable {R D : Type} [Fintype R] [Fintype D] {t p : ℕ}

theorem growing (hp : p < t) (ht : t ≤ 2^128) :
    0 ≤ sponge t (p+1) - sponge t p := by
  refine sub_nonneg.mpr (div_le_div_of_nonneg_right ?_
    (denom_pos (show 1 ≤ t by omega) ht).le)
  have h : (p : ℚ) ≤ ((p+1 : ℕ) : ℚ) := Nat.cast_le.mpr (Nat.le_succ _)
  exact mul_le_mul h (add_le_add_left h _) (add_nonneg (Nat.cast_nonneg _) zero_le_one)
    (Nat.cast_nonneg _)

def kernel {used : Finset (R × D)} {ban : Finset D}
    (hr : Fintype.card R = 2^1344) (hd : Fintype.card D = 2^256)
    (hp : p < t) (ht : t ≤ 2^128) (h : Valid used ban (p+1)) (avoid : Prop) :
    Step (R × D) t p where
  actual := ⟨real used, real_nonneg _, real_total h⟩
  model := if avoid then ⟨sim used ban, sim_nonneg _ _, sim_total h⟩
    else ⟨real used, real_nonneg _, real_total h⟩
  dominates f h0 h1 := by
    by_cases hh : avoid
    · rw [ite_eq_left hh]
      exact step_sponge h hp ht hr hd f h0 h1
    · rw [ite_eq_right hh]
      exact le_add_of_nonneg_right (growing hp ht)

theorem support {used : Finset (R × D)} {ban : Finset D}
    (hr : Fintype.card R = 2^1344) (hd : Fintype.card D = 2^256)
    (hp : p < t) (ht : t ≤ 2^128) (h : Valid used ban (p+1))
    (avoid : Prop) (x : R × D) :
    0 < (kernel hr hd hp ht h avoid).model.mass x ↔ x ∉ used ∧ (avoid → x.2 ∉ ban) := by
  by_cases hh : avoid
  · simp only [kernel, ite_true, sim_support h, hh, true_implies, and_comm]
  · simp only [kernel, ite_false, real_support h, hh, false_implies, and_true]

variable [Zero R] [Zero D] {mix : R → R ≃ R} {G : Log R D}

theorem valid (hr : Fintype.card R = 2^1344) (hd : Fintype.card D = 2^256)
    (hp : G.card < t) (ht : t ≤ 2^128) (hg : Good mix G)
    {used : Finset (R × D)} (hcard : used.card = G.card) :
    Valid used (F mix G) (G.card+1) := by
  refine ⟨congrArg (·+1) hcard, PermLog.nonempty mix G, hg.small, ?_, ?_⟩
  · rw [hr, Nat.add_sub_cancel]
    exact hp.trans_le (ht.trans (by decide +kernel))
  · rw [hd]
    exact (Nat.mul_le_mul_left 2 (hp.trans_le ht : G.card + 1 ≤ 2^128)).trans
      (by decide +kernel)

variable (hr : Fintype.card R = 2^1344) (hd : Fintype.card D = 2^256)
  (hp : G.card < t) (ht : t ≤ 2^128) (hg : Good mix G)

include hr hd hp ht hg in
/-- The fresh input x is known at this node. An unreachable input
uses the actual unused-output law on both sides. -/
def forward (x : R × D) : Step (R × D) t G.card :=
  kernel hr hd hp ht (valid hr hd hp ht hg (right_card mix hg)) (Reach mix G x.2)

include hr hd hp ht hg in
def backward : Step (R × D) t G.card :=
  kernel hr hd hp ht (valid hr hd hp ht hg (left_card mix hg)) True

include hr hd hp ht hg in
theorem forward_ok {x y : R × D} (hx : x ∉ G.image Prod.fst)
    (h : 0 < (forward hr hd hp ht hg x).model.mass y) :
    Good mix (insert (x,y) G) ∧ y ∉ G.image Prod.snd ∧
      (Reach mix G x.2 → y.2 ∉ F mix G) := by
  obtain ⟨hy,hs⟩ := (support hr hd hp ht (valid hr hd hp ht hg (right_card mix hg))
    (Reach mix G x.2) y).mp h
  exact ⟨good_insert mix hg hx hy hs, hy, hs⟩

include hr hd hp ht hg in
theorem backward_ok {x y : R × D} (hy : y ∉ G.image Prod.snd)
    (h : 0 < (backward hr hd hp ht hg).model.mass x) :
    Good mix (insert (x,y) G) ∧ x ∉ G.image Prod.fst ∧ ¬ Reach mix G x.2 := by
  obtain ⟨hx,hs⟩ := (support hr hd hp ht (valid hr hd hp ht hg (left_card mix hg))
    True x).mp h
  have hnr : ¬ Reach mix G x.2 := fun hr' => hs trivial ((memF mix G _).mpr (.inl hr'))
  exact ⟨good_insert mix hg hx hy (fun hr' => (hnr hr').elim), hx, hnr⟩

include hr hd hp ht hg in
theorem backward_mass (x : R × D) :
    (backward hr hd hp ht hg).model.mass x =
      if x.2 ∉ F mix G then
        1 / ((Fintype.card R:ℚ)*(univ \ F mix G).card) else 0 := by
  have hs : ∀ y ∈ G.image Prod.fst, y.2 ∈ F mix G := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact (memF mix G _).mpr (.inr ⟨z,hz,rfl⟩)
  simp only [backward, kernel, ite_true]
  exact PermDraw.inverse hs x

end CST2.PermOnline
#print axioms CST2.PermOnline.growing
#print axioms CST2.PermOnline.support
#print axioms CST2.PermOnline.valid
#print axioms CST2.PermOnline.forward_ok
#print axioms CST2.PermOnline.backward_ok
#print axioms CST2.PermOnline.backward_mass
