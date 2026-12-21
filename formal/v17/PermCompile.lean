import PermInverse
import PermProgram

/-! Exact compilation of an adaptive ideal-permutation experiment.
Replaying an edge in the opposite direction also counts as a hit.
Every real-only continuation uses the law of the whole conditional
permutation, so even its terminal output is preserved. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.PermCompile
open OnlineLoss OnlineCells PermLog PermStrategy PermProgram PermCompletion
set_option maxHeartbeats 3500000
set_option maxRecDepth 6200

variable {W R D : Type} [Fintype R] [Fintype D] [Zero R] [Zero D]
    {t p : ℕ} {mix : R → R ≃ R} {G : Log R D}

def Exact (t p : ℕ) (G : Log R D) (c : Program (R × D) W) (d : Exec W t p) :=
  ∀ f : W → ℚ, ((pool G).card : ℚ) * expect d true (fun w _ => f w) =
    ∑ π ∈ pool G, pay t c G π f

def Compiles (mix : R → R ≃ R) (t : ℕ) (G : Log R D) (c : Program (R × D) W) :=
  ∃ d : Exec W t G.card, Legal mix G d ∧ Exact t G.card G c d

theorem at_index {c : Program (R × D) W} (h : Compiles mix t G c) (e : G.card = p) :
    ∃ d : Exec W t p, Legal mix G d ∧ Exact t p G c d := by
  subst p
  exact h

omit [Fintype R] [Fintype D] [Zero R] [Zero D] in
theorem output_eq {X Y : Type} {s : Finset X} {u : X → Y} {x : X} {y : Y}
    (h : x ∈ child s u y) : u x = y := (mem_filter.mp h).2

theorem fresh {c : Program (R × D) W} (hp : G.card < t)
    (st : Step (R × D) t G.card) (answer : Equiv.Perm (R × D) → R × D)
    (g : R × D → Log R D) (next : R × D → Program (R × D) W)
    (law : splitLaw (pool G) answer st.actual)
    (cell : ∀ a, child (pool G) answer a = pool (g a))
    (jump : ∀ π f, pay t c G π f = pay t (next (answer π)) (g (answer π)) π f)
    (prior : ∀ a, 0 < st.model.mass a → Compiles mix t (g a) (next a) ∧
      (g a).card = G.card + 1)
    (build : ∀ d : R × D → Exec W t (G.card+1),
      (∀ a, 0 < st.model.mass a → Legal mix (g a) (d a)) →
        Legal mix G (.fresh hp st d)) :
    Compiles mix t G c := by
  have all : ∀ a, ∃ d : Exec W t (G.card+1),
      (0 < st.model.mass a → Legal mix (g a) d) ∧ Exact t _ (g a) (next a) d := by
    intro a
    by_cases ha : 0 < st.model.mass a
    · obtain ⟨d,l,e⟩ := at_index (prior a ha).1 (prior a ha).2
      exact ⟨d,fun _ => l,e⟩
    · obtain ⟨d,e⟩ := outside (t:=t) (p:=G.card+1) (pool (g a)) (next a) (g a)
      exact ⟨d,fun u => (ha u).elim,e⟩
  choose d ok using all
  refine ⟨.fresh hp st d,build d (fun a => (ok a).1),?_⟩
  intro f
  rw [expect,ite_eq_left (show true = true from rfl)]
  refine disintegrate law _ _ ?_
  intro a
  rw [cell,(ok a).2 f]
  apply sum_congr rfl
  intro π hπ
  rw [← cell] at hπ
  rw [jump,output_eq hπ]

theorem constant {c : Program (R × D) W} (w : W)
    (h : ∀ π f, pay t c G π f = f w) :
    Compiles mix t G c := by
  refine ⟨.stop w,.stop w,?_⟩
  intro f
  simp only [h,expect,sum_const,nsmul_eq_mul]

theorem replay {c u : Program (R × D) W}
    (h : ∀ π ∈ pool G, ∀ f, pay t c G π f = pay t u G π f)
    (hc : Compiles mix t G u) : Compiles mix t G c := by
  obtain ⟨d,l,e⟩ := hc
  exact ⟨d,l,fun f => (e f).trans (sum_congr rfl fun π hπ => (h π hπ f).symm)⟩

theorem common {X : Type} [Fintype X] (k : Law X) (next : X → Program (R × D) W)
    (h : ∀ a, Compiles mix t G (next a)) : Compiles mix t G (.coin k next) := by
  unfold Compiles at h
  choose d ok using h
  refine ⟨.same k d,.same (fun a _ => (ok a).1),?_⟩
  intro f
  simp only [expect,weighted,pay,fixed]
  rw [mul_sum,sum_comm (s:=pool G)]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_left_comm,← mul_sum]
  exact congrArg (k.mass a * ·) ((ok a).2 f)

end CST2.PermCompile
#print axioms CST2.PermCompile.at_index
#print axioms CST2.PermCompile.output_eq
#print axioms CST2.PermCompile.fresh
#print axioms CST2.PermCompile.constant
#print axioms CST2.PermCompile.replay
#print axioms CST2.PermCompile.common
