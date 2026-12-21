import V16TailSplit
import V16TailShape
import V16CutRate
import LimbCutoff

/-! Negative-binomial upper bound for the actual interleaved program.
At a limb request the input cursor always advances. A rejected word
leaves the number of outstanding requests unchanged. -/
open scoped Classical
noncomputable section
namespace CST2.V16TailCut
open ProductAverage LimbSampling LimbWords V16TailWords V16TailShape V16TailSplit V16CutRate
set_option maxHeartbeats 700000
set_option maxRecDepth 8500

variable {X F : Type} {p b d l : ℕ}
  (hp : p = 2013265921 ∨ p = 2130706433) (hb : b ≤ 32)

theorem finished (n : ℕ) (x : X) : fail (W:=Word) n (.done x) ≤ cap n 0 0 := by
  simp only [fail,prob,LimbCutoff.finished,reduceCtorEq,Finset.filter_false,Finset.card_empty,
    Nat.cast_zero,zero_div]
  exact nonneg _ _ _

theorem budget (n : ℕ) {s : Program Word X} (hs : Shape hp hb d l s) :
    fail n s ≤ cap n d l := by
  induction n generalizing d l s with
  | zero =>
    cases hs with
    | done x => exact finished 0 x
    | idx _ => rw [short (by omega)]; exact unit _ _
    | trial _ => rw [short (by omega)]; exact unit _ _
  | succ n ih =>
    cases hs with
    | done x => exact finished _ x
    | @idx d l c h =>
      rw [V16CutRate.index,V16TailSplit.next]
      refine (mean_mono (g := fun _ : Word => cap n d l) ?_).trans_eq (mean_const _)
      intro u
      exact ih (h ((splitBits hb u).2))
    | @trial d l c h =>
      by_cases hdl : d+l ≤ n
      · rw [← step hdl,V16TailSplit.next]
        refine (branches _ (fun u => (limb hp).read u = none)
          (b := cap n d (l+1)) (nonneg n d l) ?_ ?_).trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right (refusal hp) (nonneg n d (l+1))))
        · intro u hu
          rw [advance,hu]
          exact ih (Shape.trial h)
        · intro u hu
          obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp hu
          rw [advance,hi]
          exact ih (h i)
      · rw [short (by omega)]
        exact unit _ _

variable [Fintype F] (e : Fin p × Fin p ≃ F)

theorem single (hd : d ≤ 126) :
    prob (fun u => read hp hb e d u = none) ≤ HybridLocalSetup.fee d :=
  (budget hp hb 126 (V16TailShape.row hp hb e d)).trans_eq (fee hd)

theorem any_row {Y : Type} [Fintype Y] [Nonempty Y]
    (n : ℕ) (P : Y → Prop) (a : ℚ) (h : prob P ≤ a) :
    prob (fun u : Fin n → Y => ∃ i, P (u i)) ≤ (n:ℚ)*a := by
  refine SetupUnion.group (fun (i : Fin n) (u : Fin n → Y) => P (u i)) ?_
  intro i
  have g := V16Races.hits ({i} : Finset (Fin n)) P
  simp only [Finset.mem_singleton,forall_eq,Finset.card_singleton,pow_one] at g
  exact g.trans h

theorem batch (hd : d ≤ 126) :
    prob (fun u : Block (2^b) => ∃ i, read hp hb e d (u i) = none) ≤
      ((2^b:ℕ):ℚ)*HybridLocalSetup.fee d := by
  exact any_row (2^b) (fun u => read hp hb e d u = none) _ (single hp hb e hd)

end CST2.V16TailCut
