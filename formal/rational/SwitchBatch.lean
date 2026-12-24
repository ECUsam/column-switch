import SwitchHead

/-!
# The two-scalar P1 curve and the handoff to the sumcheck

X is the unpacked input over the challenge field. Each row uses the same
sampled encoder. Only the algebra of an honest claim is assumed here.
-/

noncomputable section
namespace ColumnSwitch
variable {F K Q R : Type} [Field F] [Fintype K] [Fintype Q] [Fintype R]

def project (X : R → K → F) (g : R → F) (k : K) : F :=
  ∑ i, g i * X i k

def form (X : R → K → F) (g : R → F) (f : K → F) : F :=
  dot f (project X g)

def line (a b : K → F) (z : F) (k : K) : F := a k + z * (b k - a k)

def curve (a b u : R → F) (z : F) (i : R) : F :=
  a i + z * (b i - a i) + z * (z - 1) * u i

/-- Reconstruct the cubic from the two endpoints and the two wire scalars. -/
def cubic (v₀ v₁ c₂ c₃ z : F) : F :=
  v₀ + z * (v₁ - v₀) + z * (z - 1) * (c₂ + z * c₃)

def c₂ (X : R → K → F) (g₀ g₁ u : R → F) (f₀ f₁ : K → F) : F :=
  form X (fun i ↦ g₁ i - g₀ i) (fun k ↦ f₁ k - f₀ k) + form X u f₀

def c₃ (X : R → K → F) (u : R → F) (f₀ f₁ : K → F) : F :=
  form X u (fun k ↦ f₁ k - f₀ k)

theorem curve_pairing (X : R → K → F) (g₀ g₁ u : R → F) (f₀ f₁ : K → F) (z : F) :
    dot (line f₀ f₁ z) (project X (curve g₀ g₁ u z)) =
      cubic (form X g₀ f₀) (form X g₁ f₁) (c₂ X g₀ g₁ u f₀ f₁) (c₃ X u f₀ f₁) z := by
  simp only [cubic, c₂, c₃, form, line, curve, dot, project, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro k _
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

theorem dot_add (w v x : K → F) :
    dot (fun k ↦ w k + v k) x = dot w x + dot v x := by
  simp [dot, add_mul, Finset.sum_add_distrib]

theorem project_pairing (w : K → F) (X : R → K → F) (g : R → F) :
    dot w (project X g) = ∑ i, g i * dot w (X i) := by
  simp only [dot, project, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro k _
  ring

variable {sample : (K → F) → Q → F} {back : (Q → F) → K → F}

/-- Use the transpose identity to move the projection through all sampled rows. -/
theorem sampled_projection (ht : Transposes sample back)
    (X : R → K → F) (g : R → F) (η : Q → F) :
    dot (back η) (project X g) = dot η (project (sample ∘ X) g) := by
  rw [project_pairing, project_pairing]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (g i * ·) (ht η (X i)).symm

/-- The initial quadratic sumcheck statement, including the authenticated batch. -/
theorem curve_batch (ht : Transposes sample back) (X : R → K → F)
    (g₀ g₁ u : R → F) (f₀ f₁ : K → F) (z : F) (η : Q → F) :
    dot (fun k ↦ line f₀ f₁ z k + back η k) (project X (curve g₀ g₁ u z)) =
      cubic (form X g₀ f₀) (form X g₁ f₁) (c₂ X g₀ g₁ u f₀ f₁) (c₃ X u f₀ f₁) z +
        dot η (project (sample ∘ X) (curve g₀ g₁ u z)) := by
  rw [dot_add, curve_pairing, sampled_projection ht]

/-- At the terminal weight vector χ the verifier can run the forward pass. -/
theorem end_weight (ht : Transposes sample back)
    (w χ : K → F) (η : Q → F) :
    dot (fun k ↦ w k + back η k) χ = dot w χ + dot η (sample χ) := by
  rw [dot_add, ht]

end ColumnSwitch
