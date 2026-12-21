import PermGlobal
import Mathlib.Data.Fintype.Perm

/-! A finite, adaptive two-way oracle program. First fix one entire
permutation. Its graph stays available for repeat queries in either
direction. Only an unseen edge uses one of t entries. The value at
a cutoff is supplied by the caller, for instance to retain an earlier
completed verification. Common coins may also depend on prior answers. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.PermProgram
open OnlineLoss
set_option maxHeartbeats 2300000
set_option maxRecDepth 5600

inductive Program (A W : Type) : Type 1
  | done (w : W)
  | coin {X : Type} [Fintype X] (k : Law X) (next : X → Program A W)
  | ask (x : A) (cut : W) (next : A → Program A W)
  | invert (y : A) (cut : W) (next : A → Program A W)

variable {A W : Type} [Fintype A] [DecidableEq A] {t p : ℕ}

def known (G : Finset (A × A)) (x : A) := x ∈ G.image Prod.fst
def seen (G : Finset (A × A)) (y : A) := y ∈ G.image Prod.snd

def fixed (t p : ℕ) (π : Equiv.Perm A) : Program A W → Finset (A × A) → Exec W t p
  | .done w, _ => .stop w
  | @Program.coin _ _ _ _ k next, G =>
    .same k fun a => fixed t p π (next a) G
  | .ask x cut next, G =>
    if known G x then fixed t p π (next (π x)) G
    else if G.card < t then fixed t p π (next (π x)) (insert (x,π x) G)
    else .stop cut
  | .invert y cut next, G =>
    if seen G y then fixed t p π (next (π.symm y)) G
    else if G.card < t then fixed t p π (next (π.symm y)) (insert (π.symm y,y) G)
    else .stop cut

def pay (t : ℕ) (c : Program A W) (G : Finset (A × A)) (π : Equiv.Perm A)
    (f : W → ℚ) : ℚ := expect (fixed t 0 π c G) true (fun w _ => f w)

omit [Fintype A] in
theorem index (π : Equiv.Perm A) (c : Program A W) (G : Finset (A × A)) (f : W → ℚ) :
    expect (fixed t p π c G) true (fun w _ => f w) = pay t c G π f := by
  unfold pay
  induction c generalizing G with
  | done => simp only [fixed,expect]
  | coin k next ih =>
    rw [fixed,fixed,expect,expect]
    exact congrArg (weighted k) (funext fun a => ih a G)
  | ask x cut next ih =>
    rw [fixed,fixed]
    split
    · exact ih _ _
    split
    · exact ih _ _
    rfl
  | invert y cut next ih =>
    rw [fixed,fixed]
    split
    · exact ih _ _
    split
    · exact ih _ _
    rfl

def flat (X : Type) [Fintype X] [Nonempty X] : Law X where
  mass _ := 1 / (Fintype.card X : ℚ)
  nonneg _ := div_nonneg zero_le_one (Nat.cast_nonneg _)
  total := by
    have h : (Fintype.card X : ℚ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
    rw [sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc,mul_one,div_self h]

omit [Fintype A] in
/-- This is used only for a real continuation with zero simulator mass.
It keeps the exact output law without imposing a simulated log there. -/
theorem outside (πs : Finset (Equiv.Perm A)) (c : Program A W) (G : Finset (A × A)) :
    ∃ d : Exec W t p, ∀ f : W → ℚ,
      (πs.card : ℚ) * expect d true (fun w _ => f w) = ∑ π ∈ πs, pay t c G π f := by
  by_cases hn : πs.Nonempty
  · let _ : Nonempty ↥πs := ⟨⟨hn.choose,hn.choose_spec⟩⟩
    refine ⟨.same (flat ↥πs) (fun z => fixed t p z.val c G),?_⟩
    intro f
    rw [← sum_coe_sort,expect,weighted,mul_sum]
    refine sum_congr rfl fun π _ => ?_
    have h : (πs.card : ℚ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr hn)).ne'
    simp only [flat,Fintype.card_coe,← mul_assoc,← mul_div_assoc,mul_one,div_self h,
      one_mul,index]
  · exact ⟨fixed t p (Equiv.refl A) c G,fun f => by simp [not_nonempty_iff_eq_empty.mp hn]⟩

def probability (t : ℕ) (c : Program A W) (bad : W → Prop) : ℚ :=
  (∑ π : Equiv.Perm A, pay t c ∅ π (fun w => if bad w then 1 else 0)) /
    Fintype.card (Equiv.Perm A)

end CST2.PermProgram
#print axioms CST2.PermProgram.index
#print axioms CST2.PermProgram.outside
