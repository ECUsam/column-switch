import ProtocolPath

/-! Enumerate failures without losing the positions of draws. The last
ordinary folds each have their own quadratic test. No multiplicity is
charged here. One transcript can refer repeatedly to the same slot. -/
open scoped Classical
noncomputable section
namespace CST2.PathEvents
open ProtocolPath ReverseFold ReverseThree ReverseBatch ReverseChain DrawLaw BatchLaw
open HonestEnd HonestRun Tensor
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800

def hit (xs : List Prop) : Prop := ∃ p ∈ xs, p

theorem cons (p : Prop) (xs : List Prop) : hit (p :: xs) ↔ p ∨ hit xs := by
  constructor
  · rintro ⟨q,h,hq⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact .inl hq
    · exact .inr ⟨q,h,hq⟩
  · rintro (hp | ⟨q,h,hq⟩)
    · exact ⟨p,List.mem_cons.mpr (.inl rfl),hp⟩
    · exact ⟨q,List.mem_cons.mpr (.inr h),hq⟩

theorem empty : ¬hit [] := by simp [hit]

variable {E : Type} [Field E]

def endTests : (n : ℕ) → Vec E n → Vec E n → List (Packet E) → List Prop
  | n+1, x, w, f::fs => accident x w f.g f.challenge ::
      endTests n (fold f.challenge x) (fold f.challenge w) fs
  | _, _, _, _ => []

theorem terminal (n : ℕ) (x w : Vec E n) (fs : List (Packet E)) :
    hit (endTests n x w fs) ↔ ¬safe n x w fs := by
  induction n generalizing fs with
  | zero => simp [endTests,empty,safe]
  | succ n ih =>
    cases fs with
    | nil => simp [endTests,empty,safe]
    | cons f fs =>
      rw [endTests,cons,ih,safe]
      exact (not_and_or.trans (or_congr not_not (Iff.rfl))).symm

variable [Fintype E] {Y : Type} {N T d : ℕ} {a : State E Y N}

def bound (_ : Path E a T d) := T

def events {Y : Type} {N T d : ℕ} {a : State E Y N} : Path E a T d → List Prop
  | .last u draw x w η _ _ fs _ =>
      ReverseEnd.miss u T x draw :: ReverseEnd.cancel u x draw η :: endTests _ x w fs
  | @Path.step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f g j u π shift flat e κ w _ _ _ _ _ _ _ _ rest =>
      let S := Restore.parents f.D f.f f.g f.mask (bound rest)
      let b := data u π shift (flat ∘ pick S (CubicLock.key e) κ)
      FiveKeys.lock e S w :: sample b T w :: cancel b w ::
        fault f (bound rest) ::
        ((f.t ≠ 0 ∧ f.t ≠ 1) ∧ fault g (bound rest)) ::
        (((f.t ≠ 0 ∧ f.t ≠ 1) ∧ (g.t ≠ 0 ∧ g.t ≠ 1)) ∧ fault j (bound rest)) ::
        events rest

theorem all (p : Path E a T d) : hit (events p) ↔ (program p).bad := by
  induction p with
  | last => rw [events,cons,cons,terminal]; rfl
  | step f g j u π shift flat e κ w key batch l k hd hg hj hdt rest ih =>
    simp only [events,cons,ih,program,ReverseChain.bind,SwitchPort.adjust,turn,
      charged, bound,or_assoc]

end CST2.PathEvents
#print axioms CST2.PathEvents.cons
#print axioms CST2.PathEvents.empty
#print axioms CST2.PathEvents.terminal
#print axioms CST2.PathEvents.all
