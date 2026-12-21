import DualRegister
import DualHeadLocal

/-! Conditional charges specialized to the registered head. Keep the
journal supplying the frozen leaves and the registered digest fixed.
Allow both scalars, public points and declarations to vary. The column
point and four declarations must be fixed on a projection history. -/
open scoped Classical
noncomputable section
namespace CST2.DualHeadTape
open Tensor DualRegister DualJournal HybridTargets Filtration
open DualHeadHistory DualHeadLocal
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000

variable {Ω Spec F K : Type} [Field F] [Field K] [Fintype F] [Fintype K]
    [Algebra F K] {p : ℕ} [CharP F p] [Fintype Ω]
    (c : Config Spec F K p) (j : Journal Spec) (d : State)
    (s : Ω → K × K) (h : Ω → Streams K)
    (a : ∀ y, Response c j (h y) ⟨d,s y⟩)
    {R S : Setoid Ω} {x : Ω}

/-- No conditioning on the public scalar values after drawing the
anchor pair is used for the first charge. -/
structure Fresh (R S : Setoid Ω) (x : Ω) : Prop where
  draw : HybridHistory.Draw R S x (fun y => (h y).anchor d) (fun y => (a y).w)
  fixed : ∀ y, R.r x y → ∀ t, S.r y t → (a t).u = (a y).u ∧ (a t).A = (a y).A

variable (fresh : Fresh c j d s h a R S x)

include fresh

theorem before :
    Before (fun y => parent c j (h y) ⟨d,s y⟩) a R S x
      (HybridDKT.matrix F c.prime c.coords (addr c j ⟨d,s x⟩)) (columns c j ⟨d,s x⟩) := by
  refine ⟨fresh.draw, fun _ _ => ⟨rfl,rfl,rfl⟩, ?_⟩
  intro y hy t ht
  obtain ⟨hu,hA⟩ := fresh.fixed y hy t ht
  have hz : (parent c j (h t) ⟨d,s t⟩).z = (parent c j (h y) ⟨d,s y⟩).z :=
    (fresh.draw.fixed y t ht).symm
  funext i
  unfold DualHead.Opening.q
  rw [hu,hA,hz]
  rfl

theorem registered :
    avg R (ind fun y => firstFail (parent c j (h y) ⟨d,s y⟩)) x ≤
      HybridLocal.anchor p .hybrid ∧
    (∀ y, R.r x y → avg S (ind fun t => secondFail (a t)) y ≤
      HybridLocal.projection p .hybrid) ∧
    avg R (ind fun y => (a y).bad (2^40)) x < (7281:ℚ)/(10^9 * 2^128) := by
  have hk : Fintype.card K = Fintype.card F ^ 3 := by
    rw [c.extension,c.size,← pow_mul]
  have charge := key_fees (N := Visible c j ⟨d,s x⟩)
    (r := fun y => parent c j (h y) ⟨d,s y⟩) (o := a)
    (R := R) (S := S) (x := x) (Y := columns c j ⟨d,s x⟩)
    c.prime c.size hk c.coords (addr c j ⟨d,s x⟩) (before c j d s h a fresh)
  exact charge

theorem all_candidates :
    avg R (ind fun y => loss (addr c j ⟨d,s y⟩) (a y)) x <
      (7281:ℚ)/(10^9 * 2^128) := by
  have hk : Fintype.card K = Fintype.card F ^ 3 := by
    rw [c.extension,c.size,← pow_mul]
  exact reader c.prime c.size hk c.coords (addr c j ⟨d,s x⟩) (before c j d s h a fresh)

end CST2.DualHeadTape
