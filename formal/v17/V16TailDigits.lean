import DualRegister

/-! The canonical little-limb pair represents a + b z in the quadratic
field. The Frobenius conjugate distinguishes the second coefficient. -/
noncomputable section
namespace CST2.V16TailDigits
open DualPackDomain DualRegister
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000

variable {Spec F K : Type} [Field F] [Field K] [Fintype F] [Fintype K]
  {p : ℕ} [CharP F p] (c : Config Spec F K p)

def pair (x : Fin p × Fin p) : F := (x.1.val : F) + x.2.val * c.symbol

theorem injective : Function.Injective (pair c) := by
  intro x y h
  unfold pair at h
  have hx := congrArg (phi (p:=p) F F) h
  simp only [map_add,map_mul,map_natCast] at hx
  have hz : phi (p:=p) F F c.symbol ≠ c.symbol := by
    rw [power,(conjugate c.prime F c.symbol c.square).1]
    exact (conjugate c.prime F c.symbol c.square).2.2
  have h₂ : (x.2.val : F) = y.2.val := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hz)
    rw [mul_sub,mul_sub]
    calc
      _ = ((x.1.val:F) + x.2.val * phi (p:=p) F F c.symbol) -
          ((x.1.val:F) + x.2.val * c.symbol) := (add_sub_add_left_eq_sub _ _ _).symm
      _ = _ := by rw [h,hx,add_sub_add_left_eq_sub]
  rw [h₂] at h
  have h₁ := add_right_cancel h
  exact Prod.ext (Fin.ext (CharP.natCast_injOn_Iio F p x.1.isLt y.1.isLt h₁))
    (Fin.ext (CharP.natCast_injOn_Iio F p x.2.isLt y.2.isLt h₂))

def digits : Fin p × Fin p ≃ F :=
  Equiv.ofBijective (pair c) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨injective c,by rw [Fintype.card_prod,Fintype.card_fin,c.size,sq]⟩)

theorem value (x : Fin p × Fin p) : digits c x = (x.1.val : F) + x.2.val * c.symbol := rfl

end CST2.V16TailDigits
