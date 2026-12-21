import FlowNeedBase

/-! A typed local observation. The emitted value comes from the
receipt itself and cannot be supplied independently as packet data. -/
namespace CST2.FlowEmitBase
open FlowNeedBase

variable {J X : Type} [Fintype X] {S S' : Supply J} {f : X → Prop}

structure Slip (S : Supply J) {X : Type} [Fintype X] (f : X → Prop) where
  key : J
  value : X
  ticket : S key f value

def lift (ext : Extends S S') (a : Slip S f) : Slip S' f :=
  ⟨a.key,a.value,ext a.key f a.value a.ticket⟩

theorem read (a : Slip S f) : One S f a.value := ⟨a.key,a.ticket⟩

theorem at_value (a : Slip S f) (x : X) (e : a.value = x) : S a.key f x :=
  e ▸ a.ticket

theorem lifted (ext : Extends S S') (a : Slip S f) : (lift ext a).value = a.value := rfl
end CST2.FlowEmitBase
#print axioms CST2.FlowEmitBase.read
#print axioms CST2.FlowEmitBase.at_value
#print axioms CST2.FlowEmitBase.lifted
