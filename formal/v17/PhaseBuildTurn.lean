import VerifiedAppendix
import ReverseFold

/-! Supply frozen tables and reply functions, then identify the actual
three fold steps at the observed coordinates. In particular, the
transcript's three challenges cannot be chosen independently of the
tape used for its lock, sample and cancellation. -/
open Finset Polynomial
open scoped Classical
noncomputable section
namespace CST2.PhaseBuildTurn
open ReverseFold DrawLaw BatchLaw ReplyModel FoldStage
set_option maxHeartbeats 3500000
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

structure Model (f : Step E (Fin n) V U) (g : Step E (Fin n) W B)
    (j : Step E (Fin n) A E) (e : (Fin m → E) ≃ₗ[E] Pair E V)
    (v : Tape (Fin R → E) (Batch E I N s) E) (T : ℕ) where
  packed : Bool
  k : ℕ
  Z : ℕ
  L : ℕ
  first : Table E V U (Batch E I N s) n Z T L R
  second : Table E W B (Batch E I N s × E) n Z T L R
  third : Table E A E (Batch E I N s × E × E) n Z T L R
  e₂ : (V →ₗ[E] E) ≃ₗ[E] Pair E W
  e₃ : (W →ₗ[E] E) ≃ₗ[E] Pair E A
  q₁ : Batch E I N s → (Fin R → E) → E[X]
  q₂ : Batch E I N s × E → (Fin R → E) → E[X]
  q₃ : Batch E I N s × E × E → (Fin R → E) → E[X]
  hZT : Z < T
  hT : T ≤ n
  hR : R = 27 ∨ R = 34
  hm : m = 8*k
  profile : (⟨packed,Fintype.card E,n,Z,T,L,R,k⟩ : CertCheck.Profile) ∈ CertCheck.profiles
  draw₁ : f = atDraw first true (fun _ => e.toLinearMap) q₁ v.2.1 v.1 v.2.2.1
  draw₂ : g = atDraw second false (fun x => FoldMaps.second x.2 e e₂) q₂
    (v.2.1,v.2.2.1) v.1 v.2.2.2.1
  draw₃ : j = atDraw third false (fun x => FoldMaps.third x.2.1 x.2.2 e e₂ e₃) q₃
    (v.2.1,v.2.2.1,v.2.2.2.1) v.1 v.2.2.2.2
  legal₁ : legal true (first.a₀ v.2.1 + first.A v.2.1 v.1) (q₁ v.2.1 v.1)
  legal₂ : let a := (v.2.1,v.2.2.1)
           legal false (second.a₀ a + second.A a v.1) (q₂ a v.1)
  legal₃ : let a := (v.2.1,v.2.2.1,v.2.2.2.1)
           legal false (third.a₀ a + third.A a v.1) (q₃ a v.1)

variable (h : Model f g j e v T)

def rates := FoldRule.charge h.packed (Fintype.card E) h.k R h.L
def r₁ := FoldRule.rule h.packed h.k 1 h.first (fun _ => e.toLinearMap) h.q₁
def r₂ := FoldRule.rule h.packed h.k 2 h.second (fun x => FoldMaps.second x.2 e h.e₂) h.q₂
def r₃ := FoldRule.rule h.packed h.k 3 h.third
  (fun x => FoldMaps.third x.2.1 x.2.2 e h.e₂ h.e₃) h.q₃

def early := FoldDraws.events (rates h) (r₁ h) (r₂ h) (r₃ h)
def folds := FoldDraws.fold (rates h) (r₁ h) (r₂ h) (r₃ h)
def budget := SharpEntry.budget true h.packed (Fintype.card E) n h.Z T h.L m R h.k

omit [Fintype I] in
theorem parents :
    (Restore.parents f.D f.f f.g f.mask T).card ≤ h.L := by
  have hd : f.D = h.first.D := congrArg Step.D h.draw₁
  have hm : f.mask = h.first.present v.2.1 := congrArg Step.mask h.draw₁
  rw [hd,hm]
  exact Restore.parents_card _ _ (h.first.lists _)

theorem prefixes [NeZero N] (data : Data E (Fin R → E) I N s) (T₀ : ℕ) :
    Adaptive.PrefixBounds (hist _ _ _) (early h) (budget h) :=
  (VerifiedAppendix.appendixA true h.packed h.k h.first h.second h.third e h.e₂ h.e₃
    h.q₁ h.q₂ h.q₃ (Restore.parents f.D f.f f.g f.mask T) data T₀
    h.hZT h.hT h.hR (parents h) h.hm h.profile).2.1

omit [Fintype I] in
theorem first : folds h 1 v = fault f T := by
  change (r₁ h v.2.1).test v.1 v.2.2.1 = fault f T
  have a := ReverseFold.test_iff h.first (fun _ => e.toLinearMap) h.q₁
    v.2.1 v.1 v.2.2.1 h.packed h.k 1 h.legal₁
  exact (propext a).trans (congrArg (fun x => fault x T) h.draw₁.symm)

omit [Fintype I] in
theorem second : folds h 2 v = ((f.t ≠ 0 ∧ f.t ≠ 1) ∧ fault g T) := by
  have a := ReverseFold.test_iff h.second (fun x => FoldMaps.second x.2 e h.e₂) h.q₂
    (v.2.1,v.2.2.1) v.1 v.2.2.2.1 h.packed h.k 2 h.legal₂
  have he : (r₂ h (v.2.1,v.2.2.1)).test v.1 v.2.2.2.1 = fault g T :=
    (propext a).trans (congrArg (fun x => fault x T) h.draw₂.symm)
  have ht : f.t = v.2.2.1 := congrArg Step.t h.draw₁
  rw [ht,← he]
  rfl

omit [Fintype I] in
theorem third : folds h 3 v =
    (((f.t ≠ 0 ∧ f.t ≠ 1) ∧ (g.t ≠ 0 ∧ g.t ≠ 1)) ∧ fault j T) := by
  have a := ReverseFold.test_iff h.third
    (fun x => FoldMaps.third x.2.1 x.2.2 e h.e₂ h.e₃) h.q₃
    (v.2.1,v.2.2.1,v.2.2.2.1) v.1 v.2.2.2.2 h.packed h.k 3 h.legal₃
  have he : (r₃ h (v.2.1,v.2.2.1,v.2.2.2.1)).test v.1 v.2.2.2.2 = fault j T :=
    (propext a).trans (congrArg (fun x => fault x T) h.draw₃.symm)
  have ht : f.t = v.2.2.1 := congrArg Step.t h.draw₁
  have hu : g.t = v.2.2.2.1 := congrArg Step.t h.draw₂
  rw [ht,hu,← he]
  rfl

end CST2.PhaseBuildTurn
#print axioms CST2.PhaseBuildTurn.parents
#print axioms CST2.PhaseBuildTurn.prefixes
#print axioms CST2.PhaseBuildTurn.first
#print axioms CST2.PhaseBuildTurn.second
#print axioms CST2.PhaseBuildTurn.third
