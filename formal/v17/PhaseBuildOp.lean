import PhaseBuildSwitch
import PhaseDeskTyped

/-! Produce the primitive switch instruction from the same stage
tables used by the path compiler. The adjacent-stage fee is selected
by coordinate one only, including its sample and cancellation tests. -/
open scoped Classical
noncomputable section
namespace CST2.PhaseBuildOp
open PhaseBuildTurn PhaseRule StageFees WorkNumbers DrawLaw BatchLaw TapeFees
open FiveKeys ReplyModel ReverseFold PhaseDeskTyped
set_option maxHeartbeats 2800000
set_option maxRecDepth 7200
variable {E I V W A U B : Type} [Field E] [Fintype E] [Fintype I]
    [AddCommGroup V] [Module E V] [Fintype V]
    [AddCommGroup W] [Module E W] [Fintype W]
    [AddCommGroup A] [Module E A] [Fintype A]
    [AddCommGroup U] [Module E U] [AddCommGroup B] [Module E B]
    {n m N s R T : ℕ}
    {f : Step E (Fin n) V U} {g : Step E (Fin n) W B} {j : Step E (Fin n) A E}
    {e : (Fin m → E) ≃ₗ[E] Pair E V}
    {v : Tape (Fin R → E) (Batch E I N s) E}

variable {r : Profile} {o a : Stage} {T₀ : ℕ}
  (h : Model f g j e v T) (d : Data E (Fin R → E) I N s)

structure Fits (r : Profile) (o a : Stage) (T₀ : ℕ) : Prop where
  adjacent : (o,a) ∈ StageFees.adjacent r
  field : Fintype.card E = size r
  message : m = o.k
  seeds : R = StageFees.seeds r a
  rows : N = o.n
  threshold : T₀ = o.T
  samples : s = o.s
  targetRows : n = a.n
  targetThreshold : T = a.T
  targetRank : h.Z = StageFees.rank r a
  packed : h.packed = r.packed
  targetSize : h.k = a.k
  targetList : h.L = a.L

def price (r : Profile) (o : Stage) (u : Fin 5) : ℚ :=
  if u.val = 1 then eta r o else beta r

variable {X : Type} {read : Tape (Fin R → E) (Batch E I N s) E → X}

omit [Fintype I] in
theorem aligned_rates (fit : Fits h r o a T₀) :
    rates h = FoldRule.charge r.packed (Fintype.card E) a.k R a.L := by
  rw [rates,fit.packed,fit.targetSize,fit.targetList]

theorem primitive_rates (fit : Fits h r o a T₀) (u : Fin 5)
    (pos : Read (Fin R → E) (Batch E I N s) E X u read)
    (cost : ℕ → ℚ) (eq : cost = FoldRule.charge r.packed (Fintype.card E) a.k R a.L)
    (l₁ : Batch E I N s → FoldDraws.Rule (Fin R → E) E (cost 1))
    (l₂ : Batch E I N s × E → FoldDraws.Rule (Fin R → E) E (cost 2))
    (l₃ : Batch E I N s × E × E → FoldDraws.Rule (Fin R → E) E (cost 3)) :
    Primitive X r (cylinder (FoldDraws.events cost l₁ l₂ l₃)
      (lock e (Restore.parents f.D f.f f.g f.mask T)) (sample d T₀) (cancel d)
      (FoldDraws.fold cost l₁ l₂ l₃) u read v) (price r o u) := by
  subst cost
  exact .turn e _ d v fit.adjacent fit.field fit.message fit.seeds fit.rows fit.threshold
    fit.samples ((parents h).trans_eq fit.targetList) u pos l₁ l₂ l₃

def test (T₀ : ℕ) (u : Fin 5)
    (read : Tape (Fin R → E) (Batch E I N s) E → X) : X → Prop :=
  cylinder (early h) (lock e (Restore.parents f.D f.f f.g f.mask T))
    (sample d T₀) (cancel d) (folds h) u read v

theorem primitive (fit : Fits h r o a T₀) (u : Fin 5)
    (pos : Read (Fin R → E) (Batch E I N s) E X u read) :
    Primitive X r (test h d T₀ u read) (price r o u) :=
  primitive_rates h d fit u pos (rates h) (aligned_rates h fit) (r₁ h) (r₂ h) (r₃ h)

def instruction {Y : Type} [Fintype X] {q : ℚ} (fit : Fits h r o a T₀) (u : Fin 5)
    (pos : Read (Fin R → E) (Batch E I N s) E X u read)
    (fee : q = price r o u) (dec : Decoder Y X) : Op Y r q :=
  .test dec (test h d T₀ u read) (fee.symm ▸ primitive h d fit u pos)

end CST2.PhaseBuildOp
#print axioms CST2.PhaseBuildOp.aligned_rates
#print axioms CST2.PhaseBuildOp.primitive_rates
#print axioms CST2.PhaseBuildOp.primitive
