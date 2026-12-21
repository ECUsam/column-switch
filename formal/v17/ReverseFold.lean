import FoldRule

/-! B.1. Solve on the entire observed support. The solver can only see
the frozen equations, the current challenge, and the recovered child.
No exceptional-point list or selected witness is an argument of solve. -/
open Finset Polynomial
open scoped Classical
noncomputable section
namespace CST2.ReverseFold
set_option maxHeartbeats 1800000

structure Step (E I V U : Type) [Field E] [AddCommGroup V] [Module E V]
    [AddCommGroup U] [Module E U] where
  D : I → V →ₗ[E] U
  mask : Finset I
  f : I → U
  g : I → U
  a : V →ₗ[E] E
  b : V →ₗ[E] E
  h : V →ₗ[E] E
  k : V →ₗ[E] E
  q : E[X]
  t : E

variable {E I V U : Type} [Field E] [Fintype I] [AddCommGroup V] [Module E V]
  [AddCommGroup U] [Module E U] (s : Step E I V U)

def seen (y : V) := univ.filter fun i =>
  Affine.hit Prod.fst Prod.snd s.D s.f s.g s.mask i (s.t,y)

def rows (x : V × V) := univ.filter fun i =>
  i ∈ s.mask ∧ s.D i x.1 = s.f i ∧ s.D i x.2 = s.g i

def old (x : V × V) : E := s.a x.1 + s.b x.2
def eval (y : V) : E := Restore.claim s.a s.b s.h s.k s.t y
def cubic (x : V × V) : E := s.h (x.1-x.2) + s.k (x.2 - (2:E) • x.1)

def input (T : ℕ) (y : V) : Prop := T ≤ (seen s y).card ∧ s.q.eval s.t = eval s y

/-- Both right-hand sides use the same set of rows. -/
def equations (y : V) (x : V × V) : Prop :=
  ∀ i ∈ seen s y, s.D i x.1 = s.f i ∧ s.D i x.2 = s.g i

def solve (y : V) : Option (V × V) :=
  if h : ∃ x, equations s y x then some h.choose else none

theorem solve_eq {Z : ℕ} (hd : RankFilter.Dist s.D Z) {y : V}
    (hz : Z < (seen s y).card) {x : V × V} (hx : equations s y x) :
    solve s y = some x := by
  have h : ∃ u, equations s y u := ⟨x,hx⟩
  rw [solve, dite_eq_left h]
  refine congrArg some (Prod.ext ?_ ?_)
  · exact hd _ hz _ _ fun i hi => (h.choose_spec i hi).1.trans (hx i hi).1.symm
  · exact hd _ hz _ _ fun i hi => (h.choose_spec i hi).2.trans (hx i hi).2.symm

variable [Fintype V] [Fintype E]

def fault (T : ℕ) : Prop :=
  s.t ∈ Restore.accident s.D s.f s.g s.mask T s.a s.b s.h s.k s.q

theorem interior {T : ℕ} (ok : ¬fault s T) : s.t ≠ 0 ∧ s.t ≠ 1 := by
  unfold fault Restore.accident at ok
  exact (LocalFold.avoid ok).2

theorem lift {Z T : ℕ} (hd : RankFilter.Dist s.D Z) (hlt : Z < T)
    (ok : ¬fault s T) (y : V) (hy : input s T y) :
    ∃ x, solve s y = some x ∧ rows s x = seen s y ∧
      y = (1-s.t) • x.1 + s.t • x.2 ∧
      s.q = LocalFold.reply s.a s.b s.h s.k x.1 x.2 ∧
      s.q.eval 0 + s.q.eval 1 = old s x ∧ s.q.coeff 3 = cubic s x := by
  obtain ⟨x,_,he,hs,hq,hv,hk⟩ := Restore.restore (show s.t ∉
    Restore.accident s.D s.f s.g s.mask T s.a s.b s.h s.k s.q from ok) hy.1 hy.2
  refine ⟨x,solve_eq s hd (hlt.trans_le hy.1) ?_,?_,he,hq,hv,hk⟩
  · intro i hi
    exact ((hs i).mp (mem_filter.mp hi).2).2
  · ext i
    simp only [rows,seen,mem_filter,mem_univ,true_and,hs i]

section Stage
open FoldStage ReplyModel
variable {C : Type} {n Z T L R m : ℕ}
    (u : Table E V U C n Z T L R) (first : Bool)
    (G : C → (Fin m → E) →ₗ[E] Pair E V)
    (q : C → (Fin R → E) → E[X]) (x : C) (z : Fin R → E) (t : E)

def atDraw : Step E (Fin n) V U :=
  let a := u.a₀ x + u.A x z
  let h := G x (Eliminate.H m z)
  ⟨u.D,u.present x,u.F₀ x,u.F₁ x,left first a h,right first a h,
    c₀ first h,c₁ first h,q x z,t⟩

theorem test_iff (packed : Bool) (k i : ℕ)
    (hq : legal (decide (i=1)) (u.a₀ x + u.A x z) (q x z)) :
    (FoldRule.rule packed k i u G q x).test z t ↔
      fault (atDraw u (decide (i=1)) G q x z t) T :=
  ⟨fun h => h.2, fun h => ⟨hq,h⟩⟩

end Stage
end CST2.ReverseFold
#print axioms CST2.ReverseFold.solve_eq
#print axioms CST2.ReverseFold.interior
#print axioms CST2.ReverseFold.lift
#print axioms CST2.ReverseFold.test_iff
