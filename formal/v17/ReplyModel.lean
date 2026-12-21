import Normalize
import Restore
import FoldMaps
import Fit

/-! From the actual scalar reply to the single affine system used for all
exceptional points. Later directions are in intercept/slope coordinates. -/
open Polynomial
noncomputable section
namespace CST2.ReplyModel
set_option maxHeartbeats 800000

abbrev Pair (E V : Type) [Field E] [AddCommGroup V] [Module E V] :=
  (V →ₗ[E] E) × (V →ₗ[E] E)

abbrev Pack (E V : Type) [Field E] [AddCommGroup V] [Module E V] := Pair E V × E

variable {E V P : Type} [Field E] [AddCommGroup V] [Module E V]
  {m R : ℕ}

def left (first : Bool) (a : Pack E V) (h : Pair E V) :=
  if first then a.1.1 else a.1.1 + h.1

def right (first : Bool) (a : Pack E V) (h : Pair E V) :=
  if first then a.1.2 else a.1.2 + (h.1 + h.2)

def c₀ (first : Bool) (h : Pair E V) := if first then h.1 else 0
def c₁ (first : Bool) (h : Pair E V) := if first then h.2 else 0

/-- Converting a propagated pair to slope coordinates retains both halves. -/
theorem halves (a : Pack E V) (u v : V →ₗ[E] E) :
    left false a (FoldMaps.slope E _ (u,v)) = a.1.1 + u ∧
    right false a (FoldMaps.slope E _ (u,v)) = a.1.2 + v := by
  simp [left, right, FoldMaps.slope_apply, add_comm u]

def legal (first : Bool) (a : Pack E V) (q : E[X]) : Prop :=
  if first then q.natDegree ≤ 4 ∧ q.eval 0 + q.eval 1 = a.2 else q.natDegree ≤ 2

def scalar (first : Bool) (t : E) (v : V) (a : Pack E V) :=
  if first then ((1-t)*a.1.1 v + t*a.1.2 v - t*a.2)/(t*(1-t))
  else (1-t)*a.1.1 v + t*a.1.2 v

def obs (first : Bool) (r : P → E) (y : P → V) : Pack E V →ₗ[E] (P → E) where
  toFun a x := scalar first (r x) (y x) a
  map_add' a b := by
    funext x
    cases first <;> simp [scalar] <;> ring
  map_smul' t a := by
    funext x
    cases first <;> simp [scalar, smul_eq_mul] <;> ring

theorem adjust (first : Bool) (a : Pack E V) (h : Pair E V) (q : E[X])
    (hq : legal first a q) :
    ∃ g : Fin 4 → E, ∀ t : E, ∀ v : V, t ≠ 0 → t ≠ 1 →
      q.eval t = Restore.claim (left first a h) (right first a h) (c₀ first h) (c₁ first h) t v →
      h.1 v + t*h.2 v + scalar first t v a = g 0 + g 1*t + g 2*t^2 +
        g 3*(if first then (1-2*t)/(t*(1-t)) else 0) := by
  cases first
  · obtain ⟨g,hg⟩ := Normalize.quadratic q hq
    refine ⟨g, ?_⟩
    intro t v _ _ hfit
    simp only [Bool.false_eq_true, ite_false, mul_zero, add_zero, ← hg t, hfit]
    simp [Restore.claim, left, right, c₀, c₁, scalar, smul_eq_mul]
    ring
  · change q.natDegree ≤ 4 ∧ q.eval 0 + q.eval 1 = a.2 at hq
    obtain ⟨g,hg⟩ := Normalize.quartic q a.2 hq.1 hq.2
    refine ⟨g, ?_⟩
    intro t v ht hu hfit
    have hn : t*(1-t) ≠ 0 := mul_ne_zero ht (sub_ne_zero.mpr hu.symm)
    simp only [ite_true, ← hg t ht hu, hfit]
    apply (eq_div_iff hn).mpr
    simp only [scalar, ite_true, add_mul, div_mul_cancel₀ _ hn]
    simp [Restore.claim, left, right, c₀, c₁, smul_eq_mul]
    ring

/-- One choice of g works simultaneously at all matching points, even
if the polynomial was chosen after z. The offset and linear map do not
depend on the reply. -/
theorem common (first : Bool) (r : P → E) (y : P → V)
    (G : (Fin m → E) →ₗ[E] Pair E V) (a₀ : Pack E V)
    (A : (Fin R → E) →ₗ[E] Pack E V) (z : Fin R → E) (q : E[X])
    (hq : legal first (a₀ + A z) q) :
    let a := a₀ + A z
    let h := G (Eliminate.H m z)
    ∃ g : Fin 4 → E, ∀ x : P, r x ≠ 0 → r x ≠ 1 →
      q.eval (r x) = Restore.claim (left first a h) (right first a h)
        (c₀ first h) (c₁ first h) (r x) (y x) →
      Fit.fits first r y G ((obs first r y).comp A) (-(obs first r y a₀)) z g x := by
  let h := G (Eliminate.H m z)
  obtain ⟨g,hg⟩ := adjust first (a₀ + A z) h q hq
  refine ⟨g, ?_⟩
  intro x ht hu hx
  have eq := hg (r x) (y x) ht hu hx
  change h.1 (y x) + r x*h.2 (y x) + obs first r y (a₀ + A z) x = _ at eq
  rw [map_add, Pi.add_apply] at eq
  unfold Fit.fits
  rw [LinearMap.comp_apply, Pi.neg_apply, sub_neg_eq_add, add_assoc, add_comm
    (obs first r y (A z) x) (obs first r y a₀ x)]
  exact eq

end CST2.ReplyModel
#print axioms CST2.ReplyModel.halves
#print axioms CST2.ReplyModel.adjust
#print axioms CST2.ReplyModel.common
