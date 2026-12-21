import FlowEmitPath
import Mathlib.Tactic.FinCases

/-! The five turn reads are not chosen by the path builder. They are
the seed, the old batch and the three scalar challenges of the one
tape in the raw protocol path. The sample and cancellation tests share
the old batch key. -/
open scoped Classical
noncomputable section
namespace CST2.IssueTurnKeys
open FlowNeedBase ReverseFold DrawLaw BatchLaw ReplyModel PhaseBuildTurn
set_option maxHeartbeats 3200000
set_option maxRecDepth 10600

section Projections
variable (Z B E : Type)

def alphabet : Fin 5 → Type
  | ⟨0,_⟩ => Z
  | ⟨1,_⟩ => B
  | _ => E

instance finite [Fintype Z] [Fintype B] [Fintype E] :
    ∀ i, Fintype (alphabet Z B E i)
  | ⟨0,_⟩ => inferInstanceAs (Fintype Z)
  | ⟨1,_⟩ => inferInstanceAs (Fintype B)
  | ⟨_+2,_⟩ => inferInstanceAs (Fintype E)

def read : (i : Fin 5) → Tape Z B E → alphabet Z B E i
  | ⟨0,_⟩ => fun w => w.1
  | ⟨1,_⟩ => fun w => w.2.1
  | ⟨2,_⟩ => fun w => w.2.2.1
  | ⟨3,_⟩ => fun w => w.2.2.2.1
  | ⟨_+4,_⟩ => fun w => w.2.2.2.2

theorem position (i : Fin 5) :
    TapeFees.Read Z B E (alphabet Z B E i) i (read Z B E i) := by
  fin_cases i
  · exact .seed (Equiv.refl Z)
  · exact .old (Equiv.refl B)
  · exact .first (Equiv.refl E)
  · exact .second (Equiv.refl E)
  · exact .last (Equiv.refl E)

theorem recover (x y : Tape Z B E)
    (same : ∀ i, read Z B E i x = read Z B E i y) : x = y :=
  Prod.ext (same 0) (Prod.ext (same 1) (Prod.ext (same 2) (Prod.ext (same 3) (same 4))))
end Projections

variable {J : Type} {Q : Supply J}
    {E I V W A U B : Type} [Field E] [Fintype E] [Fintype I]
    [AddCommGroup V] [Module E V] [Fintype V]
    [AddCommGroup W] [Module E W] [Fintype W]
    [AddCommGroup A] [Module E A] [Fintype A]
    [AddCommGroup U] [Module E U] [AddCommGroup B] [Module E B]
    {n m N s R T T₀ : ℕ}
    {f : Step E (Fin n) V U} {g : Step E (Fin n) W B} {j : Step E (Fin n) A E}
    {e : (Fin m → E) ≃ₗ[E] Pair E V}
    {v : Tape (Fin R → E) (Batch E I N s) E}
    {d : Data E (Fin R → E) I N s}

def Five (Q : Supply J) (f : Step E (Fin n) V U) (g : Step E (Fin n) W B)
    (j : Step E (Fin n) A E) (e : (Fin m → E) ≃ₗ[E] Pair E V)
    (v : Tape (Fin R → E) (Batch E I N s) E)
    (d : Data E (Fin R → E) I N s) (T₀ T : ℕ) : Prop :=
  ∃ model : Model f g j e v T, ∃ keys : Fin 5 ↪ J, ∀ i,
    Q (keys i) (PhaseBuildOp.test model d T₀ i (read _ _ _ i)) (read _ _ _ i v)

theorem group (h : Five Q f g j e v d T₀ T) :
    Nonempty (FlowEmitTurn.Group Q f g j e v d T₀ T) := by
  obtain ⟨model,keys,gets⟩ := h
  exact ⟨{
    model := model
    X := alphabet (Fin R → E) (Batch E I N s) E
    finite := finite _ _ _
    coord := read _ _ _
    pos := position _ _ _
    slip := fun i => ⟨keys i,read _ _ _ i v,gets i⟩
    separate := keys.injective
    decode := fun _ => rfl }⟩

theorem extend {Q' : Supply J} (ext : Extends Q Q') (h : Five Q f g j e v d T₀ T) :
    Five Q' f g j e v d T₀ T := by
  obtain ⟨model,keys,gets⟩ := h
  exact ⟨model,keys,fun i => ext (keys i) _ _ (gets i)⟩

variable {r : WorkNumbers.Profile} {o a : WorkNumbers.Stage}

theorem primitive (model : Model f g j e v T) (d : Data E (Fin R → E) I N s)
    (fit : PhaseBuildOp.Fits model r o a T₀) (i : Fin 5) :
    PhaseRule.Primitive (alphabet (Fin R → E) (Batch E I N s) E i) r
      (PhaseBuildOp.test model d T₀ i (read _ _ _ i)) (PhaseBuildOp.price r o i) :=
  PhaseBuildOp.primitive model d fit i (position _ _ _ i)

end CST2.IssueTurnKeys
#print axioms CST2.IssueTurnKeys.position
#print axioms CST2.IssueTurnKeys.recover
#print axioms CST2.IssueTurnKeys.group
#print axioms CST2.IssueTurnKeys.extend
#print axioms CST2.IssueTurnKeys.primitive
