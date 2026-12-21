import SetupExposure

/-! Compile a finite experiment on actual seed rows to the integer
index types in Exposure. Unused randomness may include other tables.
The distribution comparison is applied only after summing the labels. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.ExposureAssembly
open TensorCover TensorMoment SetupExposure ProductAverage
set_option maxHeartbeats 3000000
set_option maxRecDepth 7200

variable {Ω I X Z : Type} [Fintype Ω] [Fintype I] [Fintype X] [Fintype Z]

abbrev number (I : Type) [Fintype I] := (Fintype.equivFin I).symm

theorem pull (e : Ω ≃ X) (B : X → Prop) :
    prob (fun w => B (e w)) = prob B := by
  rw [prob,prob,Fintype.card_congr e]
  have h : (univ.filter fun w => B (e w)).image e = univ.filter B := by
    ext x
    simp only [mem_image,mem_filter,mem_univ,true_and]
    exact ⟨by rintro ⟨w,h,rfl⟩; exact h,fun hx =>
      ⟨e.symm x,by simpa using hx,e.apply_symm_apply _⟩⟩
  rw [← h,card_image_of_injective _ e.injective]

theorem split [Nonempty Z] (e : Ω ≃ X × Z) (B : X → Prop) :
    prob (fun w => B (e w).1) = prob B := by
  have h := pull e (fun y => B y.1)
  refine h.trans ?_
  have k : (univ.filter fun w : X × Z => B w.1) =
      (univ.filter B) ×ˢ (univ : Finset Z) := by ext x; simp
  rw [prob,prob,k,card_product,card_univ,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul]
  exact mul_div_mul_right _ _ (Nat.cast_pos.mpr Fintype.card_pos : (0:ℚ) < Fintype.card Z).ne'

theorem mono {a b : X → Prop} (h : ∀ x, a x → b x) : prob a ≤ prob b := by
  unfold prob
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card
    (fun x hx => mem_filter.mpr ⟨mem_univ _,h x (mem_filter.mp hx).2⟩))) (Nat.cast_nonneg _)

variable (p : Table) (M steps : ℕ)
    (test : I → Ω → Prop) (target : I → X → Prop)
    (charge : I → Fin (p.ω M) → ℕ → Fin (Fintype.card X) → ℕ)

theorem comparison
    (transfer : ∑ i, prob (test i) ≤ (p.ρ:ℚ) * ∑ i, prob (target i))
    (detect : ∀ i w, target i (number X w) →
      ∃ j, p.u M ≤ total (charge i j) steps w) :
    (∑ i, mass (weight Ω) (test (number I i))) ≤ (p.ρ:ℚ) *
      ∑ i, mass (weight (Fin (Fintype.card X)))
        (fun z => ∃ j, p.u M ≤ total (charge (number I i) j) steps z) := by
  simp only [measured]
  rw [Equiv.sum_comp (number I) (fun i => prob (test i))]
  apply transfer.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← Equiv.sum_comp (number I) (fun i => prob (target i))]
  apply sum_le_sum
  intro i _
  rw [← pull (number X) (target (number I i))]
  exact mono (detect (number I i))

def build [Nonempty X] (bad : Ω → Prop)
    (count : Fintype.card I ≤ p.N.choose M * (p.a*p.q^p.b)^M)
    (scale : ∀ w, bad w → p.q-1 ≤
      (TensorWitness.witnesses (fun a => test (number I a)) w).card)
    (hist : I → Fin (p.ω M) → ℕ → Setoid (Fin (Fintype.card X)))
    (dim : I → Fin (p.ω M) → ℕ → ℕ)
    (prior : ∀ i j k, k < steps → Known (hist i j k) (total (charge i j) k))
    (localBound : ∀ i j k, k < steps → Local (weight (Fin (Fintype.card X)))
      ((p.γ:ℚ)/p.q) (hist i j k) (charge i j k) (dim i j k))
    (dims : ∀ i j, ∑ k ∈ range steps, dim i j k = p.m*M)
    (transfer : ∑ i, prob (test i) ≤ (p.ρ:ℚ) * ∑ i, prob (target i))
    (detect : ∀ i w, target i (number X w) →
      ∃ j, p.u M ≤ total (charge i j) steps w) :
    Exposure p M bad where
  labels := Fintype.card I
  count := count
  test := fun a => test (number I a)
  scale := scale
  size := Fintype.card X
  positive := Fintype.card_pos
  steps := steps
  charge := fun a => charge (number I a)
  history := fun a => hist (number I a)
  dimension := fun a => dim (number I a)
  prior := fun a => prior (number I a)
  localMoment := fun a => localBound (number I a)
  dims := fun a => dims (number I a)
  change := comparison p M steps test target charge transfer detect

end CST2.ExposureAssembly
#print axioms CST2.ExposureAssembly.pull
#print axioms CST2.ExposureAssembly.split
#print axioms CST2.ExposureAssembly.mono
#print axioms CST2.ExposureAssembly.comparison
