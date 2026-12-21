import HonestRun

/-! Appendix B.1. Reverse the terminal ordinary folds after the disclosed
message has been fixed. At each draw only an accidental agreement of two
distinct quadratics is excluded. The per-draw count is uniform in the fixed
packet polynomial, message and weight. -/
open Polynomial Finset
noncomputable section
namespace CST2.HonestEnd
open HonestBatch Tensor HonestRun
set_option maxHeartbeats 1200000

variable {E : Type} [Field E] {n : ℕ}

def plain (x w : Vec E (n+1)) : E[X] :=
  LocalFold.reply (lin (side w false)) (lin (side w true))
    0 0 (side x false) (side x true)

theorem plain_degree (x w : Vec E (n+1)) : (plain x w).natDegree ≤ 2 :=
  LocalFold.plain_degree ..

theorem plain_sum (x w : Vec E (n+1)) :
    (plain x w).eval 0 + (plain x w).eval 1 = dot w x := by
  rw [plain, LocalFold.reply_endpoints, dot_halves x w]

theorem plain_eval (x w : Vec E (n+1)) (r : E) :
    (plain x w).eval r = dot (fold r w) (fold r x) := by
  change _ = lin (fold r w) (fold r x)
  simp only [plain, LocalFold.reply_eval, smul_zero, add_zero, HonestRun.fold, lin_add, lin_smul]

/-- A false polynomial and its true counterpart agree at the fresh draw. -/
def accident (x w : Vec E (n+1)) (g : E[X]) (r : E) : Prop :=
  g ≠ plain x w ∧ g.eval r = (plain x w).eval r

open scoped Classical in
theorem accident_count [Fintype E] (x w : Vec E (n+1)) (g : E[X])
    (hg : g.natDegree ≤ 2) : (univ.filter (accident x w g)).card ≤ 2 := by
  have hi : univ.filter (accident x w g) ⊆ (g - plain x w).roots.toFinset := by
    intro r hr
    obtain ⟨hne,he⟩ := (mem_filter.mp hr).2
    rw [Multiset.mem_toFinset, mem_roots (sub_ne_zero.mpr hne), IsRoot.def, eval_sub,
      sub_eq_zero]
    exact he
  exact (card_le_card hi).trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans ((natDegree_sub_le _ _).trans (max_le hg (plain_degree x w)))))

open scoped Classical in
theorem accident_prob [Fintype E] (x w : Vec E (n+1)) (g : E[X])
    (hg : g.natDegree ≤ 2) :
    ((univ.filter (accident x w g)).card : ℚ) / Fintype.card E ≤
      2 / (Fintype.card E : ℚ) := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast accident_count x w g hg

/-- The last batch is already absorbed into the input claim and weight.
Remaining packets are ordinary quadratics without new increments. -/
def ordinary : (n : ℕ) → Word E n → List (Packet E) → Prop
  | 0, _, [] => True
  | n+1, t, f::fs =>
    let z : E × Word E n := t
    f.quartic = false ∧ f.inc = 0 ∧ f.challenge = z.1 ∧ ordinary n z.2 fs
  | _, _, _ => False

def safe : (n : ℕ) → Vec E n → Vec E n → List (Packet E) → Prop
  | n+1, x, w, f::fs =>
    ¬ accident x w f.g f.challenge ∧
      safe n (fold f.challenge x) (fold f.challenge w) fs
  | _, _, _, _ => True

/-- Reverse only the terminal ordinary rounds. Equality of the final
scalars forces every honest endpoint identity back to the initial claim. -/
theorem backward (x w : Vec E n) (t : Word E n) (fs : List (Packet E)) (ν : E)
    (hshape : ordinary n t fs) (hgood : safe n x w fs)
    (hcheck : checks fs ν (value n x t * value n w t)) :
    ν = dot w x := by
  induction n generalizing fs ν with
  | zero =>
    cases fs with
    | cons f fs => simp only [ordinary] at hshape
    | nil =>
      have he : t = () := Subsingleton.elim (α := Unit) _ _
      rw [he, checks, value_last, value_last] at hcheck
      change ν = (∑ i : Unit, w i * x i)
      rw [show (univ : Finset Unit) = {()} by decide, sum_singleton, mul_comm]
      exact hcheck
  | succ n ih =>
    cases fs with
    | nil => simp only [ordinary] at hshape
    | cons f fs =>
      change E × Word E n at t
      obtain ⟨r,t⟩ := t
      have hs : f.quartic = false ∧ f.inc = 0 ∧ f.challenge = r ∧ ordinary n t fs := hshape
      obtain ⟨_,hinc,hdraw,hs⟩ := hs
      subst r
      rw [safe] at hgood
      rw [checks] at hcheck
      obtain ⟨_,hsum,_,_,hcheck⟩ := hcheck
      have he := ih (fold f.challenge x) (fold f.challenge w) t fs (f.g.eval f.challenge)
        hs hgood.2 (by rw [value_fold, value_fold]; exact hcheck)
      rw [← plain_eval] at he
      have hid : f.g = plain x w := by
        by_contra hne
        exact hgood.1 ⟨hne,he⟩
      rw [hid, plain_sum, hinc, add_zero] at hsum
      exact hsum.symm


end CST2.HonestEnd
#print axioms CST2.HonestEnd.plain_degree
#print axioms CST2.HonestEnd.plain_sum
#print axioms CST2.HonestEnd.plain_eval
#print axioms CST2.HonestEnd.accident_count
#print axioms CST2.HonestEnd.accident_prob
#print axioms CST2.HonestEnd.backward
