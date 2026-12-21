import IssueTurn
import IssueEndList
import IssueLayout

/-! Enumeration precedes the choice of keys or even the supply.
Every step contributes exactly five typed tests on the actual tape.
Terminal data are read from the raw path, including the packet list. -/
open scoped Classical
noncomputable section
namespace CST2.IssueTurnList
open FlowNeedBase IssueClaim ProtocolPath PathEvents ReverseBatch
set_option maxHeartbeats 4600000
set_option maxRecDepth 12900

variable {J E : Type} [Field E] [Fintype E]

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
    (model : Model f g j e v T) (d : Data E (Fin R → E) I N s) (T₀ : ℕ)

def turn (i : Fin 5) : Test :=
  .mk (PhaseBuildOp.test model d T₀ i (IssueTurnKeys.read _ _ _ i))
    (IssueTurnKeys.read _ _ _ i v)

theorem five {Q : Supply J} (h : Covered Q (List.ofFn (turn model d T₀))) :
    IssueTurnKeys.Five Q f g j e v d T₀ T := by
  obtain ⟨keys,gets⟩ := IssueLayout.five _ h
  exact ⟨model,keys,gets⟩

end Turn

def Layout {Y : Type} {N T d : ℕ} {a : State E Y N} : Path E a T d → Type 1
  | .last u draw x y η ν t ps wire =>
      ULift.{1} (PLift (IssueEndList.Shape (.last (T:=T) u draw x y η ν t ps wire)))
  | @Path.step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      f g j _ _ _ _ e _ v _ _ _ _ _ _ _ _ rest =>
      PhaseBuildTurn.Model f g j e v (bound rest) × Layout rest

def enumerate {Y : Type} {N T d : ℕ} {a : State E Y N} :
    (path : Path E a T d) → Layout path → List Test
  | .last u draw x y η ν t ps wire, _ =>
      IssueEndList.tests (.last (T:=T) u draw x y η ν t ps wire)
  | @Path.step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      f _ _ u π shift flat e κ _ _ _ _ _ _ _ _ _ rest, r =>
      let parents := Restore.parents f.D f.f f.g f.mask (bound rest)
      let b := data u π shift (flat ∘ pick parents (CubicLock.key e) κ)
      List.ofFn (turn r.1 b T) ++ enumerate rest r.2

def rounds {Y : Type} {N T d : ℕ} {a : State E Y N} : Path E a T d → ℕ
  | @Path.last _ _ _ _ _ k _ _ _ _ _ _ _ _ _ _ => k
  | @Path.step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rest => rounds rest

variable {Y : Type} {N T d : ℕ} {a : State E Y N} {path : Path E a T d}

def tests (r : Layout path) : List Test := enumerate path r

theorem slots (r : Layout path) {Q : Supply J} (h : Covered Q (tests r)) :
    IssueTurn.Slots Q path := by
  unfold tests at h
  induction path with
  | last u draw x y η ν t ps wire =>
    rw [enumerate] at h
    rw [IssueTurn.Slots]
    exact IssueEndList.slots r.down.down h
  | step f g j u π shift flat e κ v key batch l k hd hg hj hdt rest ih =>
    rw [enumerate] at h
    rw [IssueTurn.Slots]
    obtain ⟨head,tail⟩ := IssueLayout.append h
    exact ⟨five _ _ _ head,ih r.2 tail⟩

theorem build (r : Layout path) {Q : Supply J} (h : Covered Q (tests r)) :
    ∃ z : FlowEmitPath.Built Q E a T d, FlowEmitPath.erase z = path :=
  IssueTurn.build (slots r h)

theorem count (r : Layout path) : (tests r).length = 5*d + rounds path + 2 := by
  unfold tests
  induction path with
  | last =>
    rw [enumerate,rounds]
    simpa only [Nat.mul_zero,Nat.zero_add] using (IssueEndList.count r.down.down).2
  | step f g j u π shift flat e κ v key batch l k hd hg hj hdt rest ih =>
    rw [enumerate,List.length_append,List.length_ofFn,rounds,ih r.2]
    omega

end CST2.IssueTurnList
#print axioms CST2.IssueTurnList.five
#print axioms CST2.IssueTurnList.slots
#print axioms CST2.IssueTurnList.build
#print axioms CST2.IssueTurnList.count
