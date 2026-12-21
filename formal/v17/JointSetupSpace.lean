import JointSpace

/-! Split the independent setup seed and all preassigned rate blocks
out of the concrete execution. The residual product retains every tree
and work draw, the private capacity digits, and the branch seed. -/
noncomputable section
namespace CST2.JointSetupSpace
open ConcreteTrace FramedKey StreamFramed StreamGroup PermPath JointSpace
set_option maxHeartbeats 1600000
set_option maxRecDepth 5900

abbrev Rest (l : Label) (t : ℕ) (_X _K B : Type) :=
  Coins Unit t × ((Address l t → StreamDraw.Bank Capacity) × B)

variable {K : Type} {l : Label} {t : ℕ} (owner : Address l t → K) (X B : Type)

def extract (l : Label) (t : ℕ) (K X B : Type) :
    OtherCoins l t K X B ≃ X × Rest l t X K B where
  toFun v :=
    let a := source v
    (a.1.1.1,((((),a.1.1.2),a.1.2),a.2),(v (.inr (.inr none))).2)
  invFun p :=
    let a := p.2.1
    recover (((p.1,a.1.1.2),a.1.2),a.2) p.2.2
  left_inv v := by
    funext j
    rcases j with (_|i)|(d|(_|k)) <;> rfl
  right_inv _ := rfl

def iso : executions (Y owner X B) ≃
    ((Address l t → PadKey.Block) × X) × Rest l t X K B :=
  ((StreamGroup.pack (group owner) (read owner X B)).trans
    (Equiv.prodCongr (Equiv.refl _) (extract l t K X B))).trans
      (Equiv.prodAssoc _ _ _).symm

theorem atRate (w : executions (Y owner X B)) (i : Address l t) :
    (iso owner X B w).1.1 i = collect (group owner) (read owner X B) w i := rfl

theorem atX (w : executions (Y owner X B)) :
    (iso owner X B w).1.2 = (actual owner w).1.1.1 := rfl

theorem remaining (w : executions (Y owner X B)) :
    (iso owner X B w).2.1.1.1.2 = (actual owner w).1.1.2 ∧
    (iso owner X B w).2.1.1.2 = (actual owner w).1.2 ∧
    (iso owner X B w).2.1.2 = (actual owner w).2 := ⟨rfl,rfl,rfl⟩

end CST2.JointSetupSpace
#print axioms CST2.JointSetupSpace.atRate
#print axioms CST2.JointSetupSpace.atX
#print axioms CST2.JointSetupSpace.remaining
