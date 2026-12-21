import IssueTurnList
import IssueDegrees
import Mathlib.Data.List.OfFn

/-! Price the actual test sequence of a path. Each stage pair consumes
one ordered five-coordinate turn and only the second coordinate uses
the old table fee. The terminal step consumes the last sampling fee,
one batch fee and the eight remaining ordinary round fees. -/
open scoped Classical
noncomputable section
namespace CST2.IssueRates
open IssueClaim IssueTurnList IssueEndFees WorkNumbers ProtocolPath ReverseBatch
set_option maxHeartbeats 4300000
set_option maxRecDepth 12400

def fees (r : Profile) : List (Stage × Stage) → List ℚ
  | [] => WorkNumbers.sampling r.last :: List.replicate 9 (beta r)
  | (o,_) :: os => List.ofFn (PhaseBuildOp.price r o) ++ fees r os

theorem count (r : Profile) (os : List (Stage × Stage)) :
    (fees r os).length = 5*os.length + 10 := by
  induction os with
  | nil => simp [fees]
  | cons p os ih =>
    rcases p with ⟨o,a⟩
    rw [fees,List.length_append,List.length_ofFn,ih,List.length_cons]
    omega

theorem tabulate {r : Profile} {n : ℕ} (f : Fin n → Test) (g : Fin n → ℚ)
    (h : ∀ i, Priced r (f i) (g i)) : List.Forall₂ (Priced r) (List.ofFn f) (List.ofFn g) := by
  induction n with
  | zero =>
    rw [List.ofFn_zero,List.ofFn_zero]
    exact .nil
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ]
    exact .cons (h 0) (ih _ _ (fun i => h i.succ))

theorem append {r : Profile} {xs ys : List Test} {us vs : List ℚ}
    (h : List.Forall₂ (Priced r) xs us) (l : List.Forall₂ (Priced r) ys vs) :
    List.Forall₂ (Priced r) (xs ++ ys) (us ++ vs) := by
  induction h with
  | nil => exact l
  | cons h _ ih => exact .cons h ih

variable {E : Type} [Field E] [Fintype E]

section Turn
open ReverseFold DrawLaw BatchLaw ReplyModel PhaseBuildTurn
variable {I V W A U B : Type} [Fintype I]
    [AddCommGroup V] [Module E V] [Fintype V]
    [AddCommGroup W] [Module E W] [Fintype W]
    [AddCommGroup A] [Module E A] [Fintype A]
    [AddCommGroup U] [Module E U] [AddCommGroup B] [Module E B]
    {n m N s R T : ℕ}
    {f : Step E (Fin n) V U} {g : Step E (Fin n) W B} {j : Step E (Fin n) A E}
    {e : (Fin m → E) ≃ₗ[E] Pair E V}
    {v : Tape (Fin R → E) (Batch E I N s) E}

theorem turn_prices (model : Model f g j e v T) (d : Data E (Fin R → E) I N s) (T₀ : ℕ)
    {r : Profile} {o a : Stage} (fit : PhaseBuildOp.Fits model r o a T₀) :
    List.Forall₂ (Priced r) (List.ofFn (turn model d T₀)) (List.ofFn (PhaseBuildOp.price r o)) :=
  tabulate _ _ (fun i => IssueTurnKeys.primitive model d fit i)

end Turn

def check {Y : Type} {N T d : ℕ} {a : State E Y N} :
    (path : Path E a T d) → Layout path → Profile → List (Stage × Stage) → Prop
  | @Path.last _ _ _ n s k _ _ _ _ _ _ _ _ ps _, _, r, os =>
      match os with
      | [] => Fintype.card E = WorkNumbers.q r ^ 3 ∧ n = r.last.n ∧ s = r.last.s ∧
          T = r.last.T ∧ k = 8 ∧ IssueDegrees.Bounded ps
      | _ :: _ => False
  | @Path.step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rest, layout, r, os =>
      match os with
      | [] => False
      | (o,a) :: tail => PhaseBuildOp.Fits layout.1 r o a T ∧ check rest layout.2 r tail

variable {Y : Type} {N T d : ℕ} {a : State E Y N} {path : Path E a T d}

def Fits (layout : Layout path) (r : Profile) (os : List (Stage × Stage)) : Prop :=
  check path layout r os

theorem prices (layout : Layout path) (r : Profile) (os : List (Stage × Stage))
    (fit : Fits layout r os) :
    List.Forall₂ (Priced r) (IssueTurnList.tests layout) (fees r os) := by
  unfold Fits at fit
  unfold IssueTurnList.tests
  induction path generalizing os with
  | last =>
    cases os with
    | cons => exact False.elim fit
    | nil =>
      rw [check] at fit
      obtain ⟨hq,hn,hs,ht,hk,ok⟩ := fit
      rw [enumerate,fees]
      cases hk
      exact IssueDegrees.prices hq hn hs ht layout.down.down ok
  | step f g j u π shift flat e κ v key batch l k hd hg hj hdt rest ih =>
    cases os with
    | nil => exact False.elim fit
    | cons p os =>
      rcases p with ⟨o,z⟩
      rw [check] at fit
      rw [enumerate,fees]
      exact append (turn_prices _ _ _ fit.1) (ih layout.2 os fit.2)

end CST2.IssueRates
#print axioms CST2.IssueRates.count
#print axioms CST2.IssueRates.tabulate
#print axioms CST2.IssueRates.append
#print axioms CST2.IssueRates.turn_prices
#print axioms CST2.IssueRates.prices
