import ExposureRate

/-! E.2. Compare Swift with uniform pre-transform symbols on any
specified active support I. The bad event may examine the entire array
after any deterministic transformation. No per-message domination is
asserted or required. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.ExposureDiagonal
open ExposureTag ProductAverage
set_option maxHeartbeats 2600000
set_option maxRecDepth 6800
variable {F M I J : Type} [Field F] [AddCommGroup M] [Module F M]
    (E : M →ₗ[F] (J → F))

def run (x : I → Active M) (a : I → J → Fˣ) (i : I) : J → F :=
  output E (x i) (a i)

variable [Fintype F] [Fintype M] [Fintype J] [Fintype I] {b : ℕ}

omit [Fintype I] in
/-- Pointwise cardinality estimate for one block, counting pairs of
nonzero messages and actual unit-valued diagonal choices together. -/
theorem block (hb : b ≤ Fintype.card J) (rank : Full E b) (y : J → F) :
    (univ.filter fun z : Active M × (J → Fˣ) => output E z.1 z.2 = y).card ≤
      Fintype.card F ^ b := by
  obtain ⟨tag,sep⟩ := coding E hb rank y
  let B := univ.filter fun z : Active M × (J → Fˣ) => output E z.1 z.2 = y
  let f : Active M × (J → Fˣ) → (Fin b → F) := fun z => tag z.1 z.2
  have inj : Set.InjOn f ↑B := by
    intro x hx z hz eq
    obtain ⟨h₁,h₂⟩ := sep x.1 z.1 x.2 z.2 (mem_filter.mp hx).2 (mem_filter.mp hz).2 eq
    exact Prod.ext h₁ h₂
  have bound := card_le_univ (B.image f)
  rw [card_image_of_injOn inj,Fintype.card_fun,Fintype.card_fin] at bound
  exact bound

theorem tensor (hb : b ≤ Fintype.card J) (rank : Full E b)
    (bad : (I → J → F) → Prop) :
    (univ.filter fun z : (I → Active M) × (I → J → Fˣ) => bad (run E z.1 z.2)).card ≤
      Fintype.card F ^ (b * Fintype.card I) * (univ.filter bad).card := by
  choose tag sep using coding E hb rank
  let f := fun z : (I → Active M) × (I → J → Fˣ) =>
    ((fun i => tag (run E z.1 z.2 i) (z.1 i) (z.2 i)),run E z.1 z.2)
  have inj : Function.Injective f := by
    rintro ⟨x,a⟩ ⟨z,d⟩ eq
    have out : run E x a = run E z d := congrArg Prod.snd eq
    have tags : (fun i => tag (run E x a i) (x i) (a i)) =
        (fun i => tag (run E z d i) (z i) (d i)) := congrArg Prod.fst eq
    rw [out] at tags
    have same (i : I) : x i = z i ∧ a i = d i :=
      sep (run E z d i) (x i) (z i) (a i) (d i) (congrFun out i) rfl (congrFun tags i)
    exact Prod.ext (funext fun i => (same i).1) (funext fun i => (same i).2)
  let B := univ.filter fun z : (I → Active M) × (I → J → Fˣ) => bad (run E z.1 z.2)
  have sub : B.image f ⊆ (univ : Finset (I → Fin b → F)) ×ˢ (univ.filter bad) := by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    exact mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩⟩
  have bound := card_le_card sub
  rw [card_image_of_injective _ inj,card_product,card_univ,Fintype.card_fun,
    Fintype.card_fun,Fintype.card_fin,← pow_mul] at bound
  exact bound

theorem transfer (hb : b ≤ Fintype.card J) (rank : Full E b)
    (small : 2 * (Fintype.card J * Fintype.card I) < Fintype.card F)
    (bad : (I → J → F) → Prop) :
    (∑ x : I → Active M, prob (fun a : I → J → Fˣ => bad (run E x a))) ≤
      2 * (Fintype.card F:ℚ)^(b * Fintype.card I) * prob bad := by
  have h := ExposureRate.compare (fun x a => bad (run E x a)) bad _
    (ExposureRate.sample_size small) (tensor E hb rank bad)
  simpa only [Nat.cast_pow] using h

end CST2.ExposureDiagonal
#print axioms CST2.ExposureDiagonal.block
#print axioms CST2.ExposureDiagonal.tensor
#print axioms CST2.ExposureDiagonal.transfer
