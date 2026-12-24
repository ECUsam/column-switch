import CheckedVisible

/-! Factoring out invisible randomness commutes with each of the eight
typed challenge tests. This is an exact change of coordinates. -/
noncomputable section
open scoped Classical
namespace RationalSwitch.Wire
open Compose
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

variable {B F K : Type} [Field B] [Field K] {k l c : Bool}

variable {X Y W Z D : Type}

def withRight (u : X ≃ Y × W) (f : Y ≃ D × Z) : X ≃ D × Z × W :=
  u.trans ((Equiv.prodCongr f (Equiv.refl W)).trans (Equiv.prodAssoc D Z W))

def withLeft (u : X ≃ Y × W) (f : Y ≃ Z × D) : X ≃ (W × Z) × D :=
  (u.trans (Equiv.prodComm Y W)).trans
    ((Equiv.prodCongr (Equiv.refl W) f).trans (Equiv.prodAssoc W Z D).symm)

def Slot.pull [Fintype W] (u : X ≃ Y × W) : Slot B F K k l c Y → Slot B F K k l c X
  | .unused => .unused
  | @Slot.anchor _ _ _ _ _ _ _ _ _ _ _ v p => .anchor (withRight u v) p
  | @Slot.projection _ _ _ _ _ _ _ _ _ _ _ v p a => .projection (withRight u v) p a
  | @Slot.multiplier _ _ _ _ _ _ _ _ _ _ _ v p => .multiplier (withLeft u v) p
  | @Slot.head _ _ _ _ _ _ _ _ _ _ _ v p => .head (withLeft u v) p
  | @Slot.tail _ _ _ _ _ _ _ _ _ _ _ v p => .tail (withLeft u v) p
  | @Slot.link _ _ _ _ _ _ _ _ _ _ _ v p => .link (withLeft u v) p
  | @Slot.first _ _ _ _ _ _ _ _ _ _ _ j v q => .first j (withLeft u v) q
  | @Slot.last _ _ _ _ _ _ _ _ _ _ _ j v q => .last j (withLeft u v) q

theorem Slot.pull_tag [Fintype W] (u : X ≃ Y × W) (s : Slot B F K k l c Y) :
    (s.pull u).tag = s.tag := by cases s <;> rfl

variable {I : Type} {A V : I → Type} {spec : Journal.Layout A}
   (v : Visible spec V) (dec : Decoder V B F K k l c)

def Visible.expand : Decoder A B F K k l c := fun i xs =>
  let _ := v.finite i
  (dec i (xs.map v.project)).pull (v.split i)

variable [Field F] [Algebra B K] [Algebra F K] [Fintype F] [Fintype K]
  (d : HeadCode F K k l) (e : Layout K)

theorem Slot.pull_agree [Fintype W] (u : X ≃ Y × W) (s : Slot B F K k l c Y)
    (p : Sheet B F K l c) (x : X) :
    agree d e p x (s.pull u) ↔ agree d e p (u x).1 s := by cases s <;> rfl

theorem Visible.decode_trace (p : Sheet B F K l c) (w : Tape A) (i : I) (l₀ : List I)
    (st : Stage) :
    let src := v.expand dec i (Merkle.tracePrefix w l₀)
    let obs := dec i (Merkle.tracePrefix (fun j => v.read j (w j)) l₀)
    (src.tag = some st ∧ agree d e p (w i) src) ↔
      (obs.tag = some st ∧ agree d e p (v.read i (w i)) obs) := by
  simp only [Visible.expand, Visible.project_trace, Slot.pull_tag, Slot.pull_agree, Visible.read]

end RationalSwitch.Wire

