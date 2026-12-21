import KeyRefine

/-! An explicit key space. The tree cells are disjoint from all
sponge cells. A single residual cell holds non-rate simulator digits,
the independent initialization, and the remaining private coins. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.JointSpace
open ConcreteTrace FramedKey StreamFramed StreamGroup PermPath TreeMachine
set_option maxHeartbeats 3600000
set_option maxRecDepth 8200

abbrev Index (K : Type) (t : ℕ) := Option (Fin t) ⊕ (GateReceipt.Digest × GateReceipt.Nonce) ⊕ Option K
abbrev Private (X : Type) := X × ((GateReceipt.Digest × GateReceipt.Nonce) → GateReceipt.Digest)
abbrev Coins (X : Type) (t : ℕ) := Tape (Private X) digest t

variable {K X B : Type} {l : Label} {t n : ℕ}
    (owner : Address l t → K)

def group (i : Address l t) : Index K t := .inr (.inr (some (owner i)))

abbrev Side (l : Label) (t : ℕ) (K X B : Type) : Index K t → Type
  | .inl _ => digest
  | .inr (.inl _) => GateReceipt.Digest
  | .inr (.inr none) => X × (Address l t → StreamDraw.Bank Capacity) × B
  | .inr (.inr (some _)) => Unit

abbrev Y (X B : Type) (j : Index K t) :=
  (Cell (group owner) j → PadKey.Block) × Side l t K X B j

instance side [Fintype X] [Fintype B] (j : Index K t) : Fintype (Side l t K X B j) := by
  rcases j with i|(d|(_|i)) <;> unfold Side <;> infer_instance

instance live [Nonempty X] [Nonempty B] (j : Index K t) : Nonempty (Side l t K X B j) := by
  rcases j with i|(d|(_|i)) <;> unfold Side <;> infer_instance

def read (X B : Type) (j : Index K t) :
    Y owner X B j ≃ (Cell (group owner) j → PadKey.Block) × Side l t K X B j := Equiv.refl _

def slot (K : Type) (t : ℕ) : Option (Fin t) ↪ Index K t := ⟨Sum.inl,Sum.inl_injective⟩

def tree (X B : Type) (i : Option (Fin t)) : Y owner X B (slot K t i) ≃ digest where
  toFun y := y.2
  invFun d := (fun a => False.elim (by cases a.property),d)
  left_inv y := Prod.ext (funext fun a => False.elim (by cases a.property)) rfl
  right_inv _ := rfl

def work (X B : Type) (d : GateReceipt.Digest × GateReceipt.Nonce) :
    Y owner X B (.inr (.inl d)) ≃ GateReceipt.Digest × Fin 1 where
  toFun y := (y.2,0)
  invFun z := (fun a => False.elim (by cases a.property),z.1)
  left_inv y := Prod.ext (funext fun a => False.elim (by cases a.property)) rfl
  right_inv _ := Prod.ext rfl (Subsingleton.elim _ _)

def atRest : TreeSlots.Rest (Y owner X B) (slot K t) → Private X :=
  fun rest => ((rest ⟨.inr (.inr none),by rintro ⟨i,h⟩; cases h⟩).2.1,
    fun d => (rest ⟨.inr (.inl d),by rintro ⟨i,h⟩; cases h⟩).2)

abbrev OtherCoins (l : Label) (t : ℕ) (K X B : Type) := ∀ j, Side l t K X B j

def source (v : OtherCoins l t K X B) : Coins X t :=
  ((((v (.inr (.inr none))).1,fun d => v (.inr (.inl d))), fun i => v (.inl (some i))),v (.inl none))

def recover (a : Coins X t) (b : (Address l t → StreamDraw.Bank Capacity) × B) :
    OtherCoins l t K X B
  | .inl none => a.2
  | .inl (some i) => a.1.2 i
  | .inr (.inl d) => a.1.1.2 d
  | .inr (.inr none) => (a.1.1.1,b)
  | .inr (.inr (some _)) => ()

def spare (idx : Fin n ≃ Coins X t × B) :
    OtherCoins l t K X B ≃ Spare l t n where
  toFun v := ((v (.inr (.inr none))).2.1,idx.symm (source v,(v (.inr (.inr none))).2.2))
  invFun w := recover (idx w.2).1 (w.1,(idx w.2).2)
  left_inv v := by
    dsimp only
    rw [Equiv.apply_symm_apply]
    funext i
    rcases i with (_|j)|(d|(_|k)) <;> rfl
  right_inv w := by
    change (w.1,idx.symm (idx w.2)) = w
    rw [Equiv.symm_apply_apply]

theorem pick (idx : Fin n ≃ Coins X t × B) (v : OtherCoins l t K X B) :
    (idx (spare idx v).2).1 = source v := by
  simp only [spare,Equiv.coe_fn_mk,Equiv.apply_symm_apply]

def actual (w : executions (Y owner X B)) : Coins X t :=
  let z := TreeSlots.iso (slot K t) (tree owner X B) w
  ((atRest owner z.1.1,z.1.2),z.2)

theorem split (v : Address l t → PadKey.Block) (u : OtherCoins l t K X B) :
    actual owner ((StreamGroup.pack (group owner) (read owner X B)).symm (v,u)) =
      source u := rfl

end CST2.JointSpace
#print axioms CST2.JointSpace.pick
#print axioms CST2.JointSpace.split
