import FramedLayout

/-! Bundle all budget-reachable rate blocks of each key into one
coordinate. Auxiliary coins are separated before choosing any
alignment of the Merkle and permutation logs. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.StreamGroup
open FramedKey StreamFramed PermPath ConcreteTrace
set_option maxHeartbeats 3700000
set_option maxRecDepth 7000

variable {I J X : Type} {Y T : J → Type} (owner : I → J)
abbrev Cell (j : J) := {i : I // owner i = j}
variable (slot : ∀ j, Y j ≃ (Cell owner j → X) × T j)

def collect (v : executions Y) (i : I) : X := (slot (owner i) (v (owner i))).1 ⟨i,rfl⟩

def pack : executions Y ≃ (I → X) × (∀ j, T j) where
  toFun w := (collect owner slot w, fun j => (slot j (w j)).2)
  invFun p j := (slot j).symm ((fun i => p.1 i.val),p.2 j)
  left_inv w := by
    funext j
    apply (slot j).injective
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · funext i
      obtain ⟨i,rfl⟩ := i
      rfl
    · rfl
  right_inv p := by
    apply Prod.ext
    · funext i
      simp only [collect, Equiv.apply_symm_apply]
    · funext j
      simp only [Equiv.apply_symm_apply]

theorem exchange (w v : executions Y) (i : I) (h : w (owner i) = v (owner i)) :
    collect owner slot w i = collect owner slot v i := by
  unfold collect
  rw [h]

variable {l : Label} {t n : ℕ} {Z : Type}
abbrev Spare (l : Label) (t n : ℕ) :=
  (Address l t → StreamDraw.Bank Capacity) × Fin n

variable (group : Address l t → J)
    (read : ∀ j, Y j ≃ (Cell group j → PadKey.Block) × T j)
    (aux : (Address l t → PadKey.Block) → (∀ j, T j) ≃ Spare l t n × Z)

def arrange : executions Y ≃ Sample l t n × Z :=
  (pack group read).trans
    { toFun := fun p => (StreamGlobal.factor.symm (p.1,(aux p.1 p.2).1),(aux p.1 p.2).2)
      invFun := fun w =>
        let v := StreamGlobal.factor w.1
        (v.1,(aux v.1).symm (v.2,w.2))
      left_inv := by
        rintro ⟨blocks,other⟩
        change (blocks,(aux blocks).symm (aux blocks other)) = _
        rw [Equiv.symm_apply_apply]
      right_inv := by
        rintro ⟨w,z⟩
        let v := StreamGlobal.factor w
        change (StreamGlobal.factor.symm (v.1,(aux v.1 ((aux v.1).symm (v.2,z))).1),
          (aux v.1 ((aux v.1).symm (v.2,z))).2) = _
        rw [Equiv.apply_symm_apply]
        rfl }

theorem atAddress (w : executions Y) (i : Address l t) :
    ((FramedLayout.project (arrange group read aux) w).1 i).1 =
      (read (group i) (w (group i))).1 ⟨i,rfl⟩ := rfl

end CST2.StreamGroup
#print axioms CST2.StreamGroup.exchange
#print axioms CST2.StreamGroup.atAddress
