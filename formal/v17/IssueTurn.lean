import IssueEnd
import IssueTurnKeys

/-! Recover an emitted path from only the algebra of a raw path and
typed, keyed observations of its coordinates. The five keys in each
turn are distinct. Reuse between different turns is not ruled out. -/
open scoped Classical
noncomputable section
namespace CST2.IssueTurn
open FlowNeedBase ReverseBatch ProtocolPath PathEvents
set_option maxHeartbeats 4100000
set_option maxRecDepth 11100

variable {J E : Type} [Field E] [Fintype E] {Q : Supply J}

def Slots (Q : Supply J) {Y : Type} {N T d : ℕ} {a : State E Y N} : Path E a T d → Prop
  | .last u draw x y η ν t ps wire =>
      IssueEnd.Slots Q (.last (T:=T) u draw x y η ν t ps wire)
  | @Path.step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      f g j u π shift flat e κ v _ _ _ _ _ _ _ _ rest =>
      let parents := Restore.parents f.D f.f f.g f.mask (bound rest)
      let b := data u π shift (flat ∘ pick parents (CubicLock.key e) κ)
      IssueTurnKeys.Five Q f g j e v b T (bound rest) ∧ Slots Q rest

variable {Y : Type} {N T d : ℕ} {a : State E Y N} {path : Path E a T d}

theorem build (h : Slots Q path) :
    ∃ z : FlowEmitPath.Built Q E a T d, FlowEmitPath.erase z = path := by
  induction path with
  | last u draw x y η ν t ps wire =>
    rw [Slots] at h
    exact IssueEnd.build h
  | step f g j u π shift flat e κ v key batch l k hd hg hj hdt rest ih =>
    rw [Slots] at h
    obtain ⟨group⟩ := IssueTurnKeys.group h.1
    obtain ⟨tail,ht⟩ := ih h.2
    refine ⟨.step f g j u π shift flat e κ v key batch l k hd hg hj hdt group tail,?_⟩
    subst rest
    rfl

theorem extend {Q' : Supply J} (ext : Extends Q Q') (h : Slots Q path) :
    Slots Q' path := by
  induction path with
  | last u draw x y η ν t ps wire =>
    rw [Slots] at h ⊢
    exact IssueEnd.extend ext h
  | step f g j u π shift flat e κ v key batch l k hd hg hj hdt rest ih =>
    rw [Slots] at h ⊢
    exact ⟨IssueTurnKeys.extend ext h.1,ih h.2⟩

theorem demand (h : Slots Q path) : FlowNeed.PathNeed Q path := by
  obtain ⟨z,eq⟩ := build h
  rw [← eq]
  exact FlowEmitPath.need z

end CST2.IssueTurn
#print axioms CST2.IssueTurn.build
#print axioms CST2.IssueTurn.extend
#print axioms CST2.IssueTurn.demand
