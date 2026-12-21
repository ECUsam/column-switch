import SetupProduct

/-! Both tensor profiles over the two quadratic Bear fields. There are
no inputs for support sizes, moment estimates, rank of the Cauchy seed
or list bounds. The table law is the indicated product distribution. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.GeneratedSetup
open TensorProfile TensorSetup SetupProduct
set_option maxHeartbeats 4500000
set_option maxRecDepth 8500

def Prime (p : ℕ) := p = 2013265921 ∨ p = 2130706433

variable {p : ℕ} {F E Ω : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype E] [Nonempty E] [Fintype Ω]

theorem big (hp : Prime p) : 264 < p := by rcases hp with rfl|rfl <;> decide

omit [Field F] [DecidableEq F] in
theorem field (hp : Prime p) (q : Fintype.card F = p^2) :
    GeoSetup.Bear (Fintype.card F) := by
  rw [q]
  exact Or.imp (fun e => congrArg (fun n : ℕ => n^2) e)
    (fun e => congrArg (fun n : ℕ => n^2) e) hp

theorem odd (F : Type) [Field F] [CharP F p] (hp : Prime p) : (2:F) ≠ 0 := by
  have h : ¬p ∣ 2 := fun d =>
    (not_lt.mpr (Nat.le_of_dvd (by decide) d)) (lt_trans (by decide : 2 < 264) (big hp))
  simpa using mt (CharP.cast_eq_zero_iff F p 2).mp h

abbrev World (F : Type) [Field F] : Family → Type
  | .swift => SwiftWorld F
  | .dense => DenseWorld F

instance enum (u : Family) : Fintype (World F u) := by
  cases u <;> unfold World <;> infer_instance

instance live (u : Family) : Nonempty (World F u) := by
  cases u <;> unfold World <;> infer_instance

def tables : (u : Family) → (Ω ≃ World F u × E) → Matrices Ω F
  | .swift, e => SwiftPack.tables (SetupProduct.swift e)
  | .dense, e => DenseSetup.tables (SetupProduct.dense e)

variable [CharP F p] (hp : Prime p) (q : Fintype.card F = p^2)

def proof (hp : Prime p) (q : Fintype.card F = p^2) :
    (u : Family) → (e : Ω ≃ World F u × E) → GeoSetup.Witness (tables u e) u
  | .swift, e => SwiftPack.diagonal (SetupProduct.swift e) p (big hp) (odd F hp) (field hp q)
  | .dense, e => DenseSetup.full (SetupProduct.dense e) (odd F hp)

theorem registered (hp : Prime p) (u : Family) : profile u p ∈ WorkNumbers.profiles := by
  rcases hp with rfl|rfl <;> cases u <;> simp [profile,WorkNumbers.profiles]

include hp q in
theorem lists [Nonempty Ω] (u : Family) (e : Ω ≃ World F u × E) :
    ProductAverage.prob (fun w => ¬Lists (tables u e) p u w) ≤ (profile u p).setup := by
  let cert := proof hp q u e
  let good := events (tables u e) p u (GeoSetup.evidence _ (field hp q) u cert)
  refine le_trans ?_ (SetupUnion.once good (registered hp u))
  exact ExposureAssembly.mono (fun w hw => by
    by_contra h
    exact hw (GeoSetup.lists _ (field hp q) p u cert w h))

end CST2.GeneratedSetup
#print axioms CST2.GeneratedSetup.big
#print axioms CST2.GeneratedSetup.field
#print axioms CST2.GeneratedSetup.odd
#print axioms CST2.GeneratedSetup.registered
#print axioms CST2.GeneratedSetup.lists
