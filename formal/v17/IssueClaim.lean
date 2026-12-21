import FlowUse

/-! A typed challenge claim retains its whole test and the value in
the proposed opening. No acceptance information is stored. -/
open scoped Classical
noncomputable section
namespace CST2.IssueClaim
open FramedKey JointCodec FlowOwner FlowDraw PhaseKeys FlowNeedBase
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

inductive Test : Type 1 where
  | mk {T : Type} [Fintype T] (test : T → Prop) (value : T) : Test

variable {J : Type} {Q : Supply J}
def Holds (Q : Supply J) (j : J) : Test → Prop
  | @Test.mk T h f x => @Q j T h f x

def Covered (Q : Supply J) (xs : List Test) : Prop :=
  ∃ keys : Fin xs.length ↪ J, ∀ i, Holds Q (keys i) (xs.get i)

theorem single {T : Type} [Fintype T] {f : T → Prop} {x : T}
    (h : Covered Q [.mk f x]) : One Q f x := by
  obtain ⟨k,ok⟩ := h
  exact ⟨k 0,ok 0⟩

end CST2.IssueClaim
#print axioms CST2.IssueClaim.single
