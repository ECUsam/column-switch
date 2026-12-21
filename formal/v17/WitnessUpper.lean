import WitnessSet
import Enumerate

/-! Ordinary basis positions and extension counts. A basis need not be
canonical. Upper bounds use a union over all choices of its positions. -/
open Finset Module
open scoped Classical
noncomputable section
namespace CST2.Witness
open RowSpan Retain Exceptional
set_option maxHeartbeats 1000000

variable {E P V I U : Type} [Field E] [Fintype E] [AddCommGroup V] [Module E V]
  [FiniteDimensional E V] [AddCommGroup U] [Module E U] [Fintype I] [Fintype P]
  {r : P → E} {y : P → V} {D : I → V →ₗ[E] U} {F₀ F₁ : I → U}
  {present : Finset I} {Z T L : ℕ}

theorem fixed_dim (h : Data r y D F₀ F₁ present Z T L) (j d : ℕ)
    (B : Finset (Fin j → P)) (hd : ∀ w ∈ B, dim r y w = d) :
    (B.card:ℚ) ≤ (j.choose d:ℚ) * ((Fintype.card E:ℚ)*L)^d *
      ((L:ℚ)*Fintype.card I*rate (Fintype.card I) Z T ^ (d-2))^(j-d) := by
  let C := (L:ℚ)*Fintype.card I*rate (Fintype.card I) Z T ^ (d-2)
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (pow_nonneg (zero_le_one.trans (rate_one_le h.hZT h.hT)) _)
  have hcard : (Fintype.card P:ℚ) ≤ (Fintype.card E:ℚ)*L := by exact_mod_cast h.card_bound
  apply le_trans (Enumerate.bound E (point r y) j d B hd C hC ?_)
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard _)
        (Nat.cast_nonneg _)) (pow_nonneg hC _)
  · intro w hw
    unfold C
    rw [← hd w hw]
    exact h.hull_bound w

theorem upper (h : Data r y D F₀ F₁ present Z T L) (strong : Bool)
    (S : ℕ → ℕ) (J j : ℕ) :
    let c := rate (Fintype.card I) Z T
    ((witnesses r y strong (Fintype.card I) c S J j).card:ℚ) ≤
      count strong (Fintype.card E) (Fintype.card I) L c S J j := by
  intro c
  let W := witnesses r y strong (Fintype.card I) c S J j
  unfold count
  split
  next hj =>
    let A := ranks strong (Fintype.card I) c S j
    let B := fun d => W.filter fun w => dim r y w = d
    have hs : W ⊆ A.biUnion B := by
      intro w hw
      exact mem_biUnion.mpr ⟨dim r y w, (mem_witnesses.mp hw).2 hj,mem_filter.mpr ⟨hw,rfl⟩⟩
    have hb : W.card ≤ ∑ d ∈ A, (B d).card := (card_le_card hs).trans card_biUnion_le
    apply le_trans (show (W.card:ℚ) ≤ ∑ d ∈ A, ((B d).card:ℚ) by exact_mod_cast hb)
    exact sum_le_sum fun d _ => fixed_dim h j d (B d) (fun _ hw => (mem_filter.mp hw).2)
  next =>
    have hw : W.card ≤ Fintype.card P ^ j := by
      simpa only [Fintype.card_fun,Fintype.card_fin] using card_le_univ W
    have hcard : (Fintype.card P:ℚ) ≤ (Fintype.card E:ℚ)*L := by exact_mod_cast h.card_bound
    exact (show (W.card:ℚ) ≤ (Fintype.card P:ℚ)^j by exact_mod_cast hw).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard _)

end CST2.Witness
#print axioms CST2.Witness.fixed_dim
#print axioms CST2.Witness.upper
