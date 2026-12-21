import ReverseChain
import VerifiedAppendix

/-! Wiring the three finite draws to the deterministic reverse solves.
The output is the actual scalar word at the end of the third fold. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.SwitchPort
open scoped Polynomial
open ReverseFold ReverseThree ReverseBatch ReverseChain FoldStage DrawLaw
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500

variable {E V U : Type} [Field E] [AddCommGroup V] [Module E V] {n T : ℕ}

def port (j : Step E (Fin n) V E) : State E V n where
  present := j.mask
  delta y := ReverseFold.eval j y - j.q.eval j.t
  residual y i := j.D i y - ((1-j.t) • j.f i + j.t • j.g i)

theorem exact_port (j : Step E (Fin n) V E) (y : V) :
    support (port j) y = seen j y := by
  ext i
  constructor
  · intro h
    have ha := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_univ _,ha.1,sub_eq_zero.mp ha.2⟩
  · intro h
    have ha := (mem_filter.mp h).2
    exact mem_filter.mpr ⟨ha.1,sub_eq_zero.mpr ha.2⟩

theorem valid_port (j : Step E (Fin n) V E) (y : V) :
    valid (port j) T y ↔ input j T y := by
  unfold valid input
  rw [exact_port]
  exact and_congr_right fun _ => sub_eq_zero.trans eq_comm

def adjust (j : Step E (Fin n) V E) {X : Type} {src : X → Prop}
    (p : Leg src (input j T)) : Leg src (valid (port j) T) where
  run := p.run
  accept := p.accept
  bad := p.bad
  back h ok y hy := p.back h ok y ((valid_port j y).mp hy)

section Rules
variable [Fintype V] [AddCommGroup U] [Module E U]
  {C : Type} {d L R m : ℕ}
  (u : Table E V U C n d T L R)
  (e : (Fin m → E) ≃ₗ[E] ReplyModel.Pair E V)
  (q : C → (Fin R → E) → E[X]) (x : C) (z : Fin R → E) (t : E)

theorem at_key (y : V × V) : cubic (atDraw u true (fun _ => e.toLinearMap) q x z t) y =
    CubicLock.key e z y := rfl

theorem entry_card :
    (Restore.parents u.D (u.F₀ x) (u.F₁ x) (u.present x) T).card ≤ L :=
  Restore.parents_card _ _ (u.lists x)

end Rules

section Coverage
variable [Fintype E] [Fintype V] [AddCommGroup U] [Module E U]
    {W A B I Z H : Type} [Fintype I] [AddCommGroup W] [Module E W] [Fintype W]
    [AddCommGroup A] [Module E A] [Fintype A] [AddCommGroup B] [Module E B]
    (f : Step E I V U) (g : Step E I W B) (j : Step E I A E)
    (q : ℕ → ℚ) (s₁ : H → FoldDraws.Rule Z E (q 1))
    (s₂ : H × E → FoldDraws.Rule Z E (q 2))
    (s₃ : H × E × E → FoldDraws.Rule Z E (q 3)) (w : Tape Z H E)

/-- Exact pointwise match to the local tests used by the A.4 charges.
The three test equivalences are ReverseFold.test_iff on legal replies. -/
theorem fault_iff (e₁ : f.t = w.2.2.1) (e₂ : g.t = w.2.2.2.1)
    (h₁ : (s₁ w.2.1).test w.1 w.2.2.1 ↔ fault f T)
    (h₂ : (s₂ (w.2.1,w.2.2.1)).test w.1 w.2.2.2.1 ↔ fault g T)
    (h₃ : (s₃ (w.2.1,w.2.2.1,w.2.2.2.1)).test w.1 w.2.2.2.2 ↔ fault j T) :
    charged f g j T ↔ FoldDraws.fold q s₁ s₂ s₃ 1 w ∨
      FoldDraws.fold q s₁ s₂ s₃ 2 w ∨ FoldDraws.fold q s₁ s₂ s₃ 3 w := by
  simp only [charged,FoldDraws.fold,h₁,h₂,h₃,e₁,e₂]

end Coverage
end CST2.SwitchPort
#print axioms CST2.SwitchPort.exact_port
#print axioms CST2.SwitchPort.valid_port
#print axioms CST2.SwitchPort.at_key
#print axioms CST2.SwitchPort.entry_card
#print axioms CST2.SwitchPort.fault_iff
