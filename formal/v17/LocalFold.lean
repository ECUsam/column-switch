import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
The fresh challenge of Appendix A.3. A fixed reply may have been chosen
after all earlier draws. Only the newly sampled challenge is uniform.
The finite parent family and the explained exceptional challenges are
both fixed before this last draw.
-/
open Polynomial Finset
open scoped Classical
noncomputable section
namespace CST2.LocalFold
set_option maxHeartbeats 600000
variable {E P : Type} [Field E]

/-- The challenge can hit an explained exception, either endpoint, or
an accidental equality with a genuinely different parent polynomial. -/
def bad (ex : Finset E) (parents : Finset P) (f : P → E[X]) (g : E[X]) : Finset E :=
  (ex ∪ {0,1}) ∪ (parents.filter (fun p => f p ≠ g)).biUnion
    (fun p => (f p - g).roots.toFinset)

variable {ex : Finset E} {parents : Finset P} {f : P → E[X]} {g : E[X]} {r : E}
  {p : P} {S L d : ℕ}

theorem mem_bad :
    r ∈ bad ex parents f g ↔ r ∈ ex ∨ r = 0 ∨ r = 1 ∨
      ∃ p ∈ parents, f p ≠ g ∧ (f p).eval r = g.eval r := by
  simp only [bad, mem_union, mem_insert, mem_singleton, mem_biUnion,
    mem_filter, Multiset.mem_toFinset, or_assoc]
  refine or_congr_right (or_congr_right (or_congr_right ?_))
  constructor
  · rintro ⟨q,⟨hq,hneq⟩,hroot⟩
    rw [mem_roots (sub_ne_zero.mpr hneq), IsRoot.def, eval_sub, sub_eq_zero] at hroot
    exact ⟨q,hq,hneq,hroot⟩
  · rintro ⟨q,hq,hneq,hroot⟩
    refine ⟨q,⟨hq,hneq⟩,?_⟩
    rw [mem_roots (sub_ne_zero.mpr hneq), IsRoot.def, eval_sub, sub_eq_zero]
    exact hroot

theorem card_bad (hX : ex.card < S) (hL : parents.card ≤ L)
    (hf : ∀ p ∈ parents, (f p).natDegree ≤ d) (hg : g.natDegree ≤ d) :
    (bad ex parents f g).card ≤ S+2+L*d := by
  have hends : ({0,1} : Finset E).card ≤ 2 := by
    simpa only [card_singleton] using card_insert_le (0 : E) ({1} : Finset E)
  unfold bad
  refine (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add hX.le hends)) ?_)
  refine card_biUnion_le.trans ?_
  let t := parents.filter (fun p => f p ≠ g)
  calc
    _ ≤ ∑ _p ∈ t, d := by
      apply sum_le_sum
      intro q hq
      exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
        ((natDegree_sub_le _ _).trans (max_le (hf _ (mem_filter.mp hq).1) hg)))
    _ = t.card * d := by simp
    _ ≤ L*d := Nat.mul_le_mul_right d ((card_filter_le _ _).trans hL)

theorem prob_bad [Fintype E] (hX : ex.card < S) (hL : parents.card ≤ L)
    (hf : ∀ p ∈ parents, (f p).natDegree ≤ d) (hg : g.natDegree ≤ d) :
    ((bad ex parents f g).card : ℚ) / Fintype.card E ≤
      ((S : ℚ) + 2 + L*d) / Fintype.card E := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast card_bad hX hL hf hg

theorem identity_of_good (ok : r ∉ bad ex parents f g)
    (hp : p ∈ parents) (he : (f p).eval r = g.eval r) : f p = g := by
  by_contra hn
  exact ok (mem_bad.mpr (.inr (.inr (.inr ⟨p,hp,hn,he⟩))))

theorem avoid (ok : r ∉ bad ex parents f g) : r ∉ ex ∧ r ≠ 0 ∧ r ≠ 1 :=
  ⟨fun h => ok (mem_bad.mpr (.inl h)), fun h => ok (mem_bad.mpr (.inr (.inl h))),
    fun h => ok (mem_bad.mpr (.inr (.inr (.inl h))))⟩

variable {V : Type} [AddCommGroup V] [Module E V]
  (w₀ w₁ h₀ h₁ : V →ₗ[E] E) (x₀ x₁ : V)

/-- Pair a fixed functional with the affine interpolation of both halves. -/
def blend (w : V →ₗ[E] E) (x₀ x₁ : V) : E[X] :=
  (1-X) * C (w x₀) + X * C (w x₁)

def reply : E[X] :=
  (1-X) * blend w₀ x₀ x₁ + X * blend w₁ x₀ x₁ +
    X*(1-X) * (blend h₀ x₀ x₁ + X * blend h₁ x₀ x₁)

theorem reply_eval (t : E) :
    (reply w₀ w₁ h₀ h₁ x₀ x₁).eval t =
      ((1-t) • w₀ + t • w₁ + (t*(1-t)) • (h₀ + t • h₁))
        ((1-t) • x₀ + t • x₁) := by
  simp [reply, blend]
  ring

theorem reply_endpoints :
    (reply w₀ w₁ h₀ h₁ x₀ x₁).eval 0 + (reply w₀ w₁ h₀ h₁ x₀ x₁).eval 1 =
      w₀ x₀ + w₁ x₁ := by simp [reply, blend]

theorem expansion :
    reply w₀ w₁ h₀ h₁ x₀ x₁ =
      C (w₀ x₀) +
      C (w₀ x₁ + w₁ x₀ - 2*w₀ x₀ + h₀ x₀) * X +
      C (w₁ x₁ - w₀ x₁ - w₁ x₀ + w₀ x₀ + h₀ x₁ - 2*h₀ x₀ + h₁ x₀) * X^2 +
      C (h₀ x₀ - h₀ x₁ + h₁ x₁ - 2*h₁ x₀) * X^3 +
      C (h₁ x₀ - h₁ x₁) * X^4 := by
  simp only [reply, blend, map_add, map_sub, map_mul, map_ofNat]
  ring

theorem reply_cubic :
    (reply w₀ w₁ h₀ h₁ x₀ x₁).coeff 3 =
      h₀ (x₀-x₁) + h₁ (x₁ - (2:E) • x₀) := by
  simp only [expansion, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  norm_num [map_sub, map_smul, smul_eq_mul]
  ring

theorem reply_degree : (reply w₀ w₁ h₀ h₁ x₀ x₁).natDegree ≤ 4 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  simp only [expansion, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  split_ifs <;> first | omega | simp

theorem plain_degree : (reply w₀ w₁ 0 0 x₀ x₁).natDegree ≤ 2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  simp only [expansion, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
    LinearMap.zero_apply]
  split_ifs <;> first | omega | simp

end CST2.LocalFold
#print axioms CST2.LocalFold.mem_bad
#print axioms CST2.LocalFold.card_bad
#print axioms CST2.LocalFold.prob_bad
#print axioms CST2.LocalFold.identity_of_good
#print axioms CST2.LocalFold.avoid
#print axioms CST2.LocalFold.reply_eval
#print axioms CST2.LocalFold.reply_endpoints
#print axioms CST2.LocalFold.expansion
#print axioms CST2.LocalFold.reply_cubic
#print axioms CST2.LocalFold.reply_degree
#print axioms CST2.LocalFold.plain_degree
