import HybridDKTScalar
import HybridJohnson

/-! The scalar word in the external theorem is over the full evaluation
domain. Feed it a zero extension of any partial word. The restriction
argument does not ask the prover to fill or identify missing columns. -/
open Finset Polynomial
open scoped Classical
noncomputable section
namespace CST2.HybridDKT
open HybridJohnson
set_option maxHeartbeats 1800000

variable {F I J : Type} [Field F] [Fintype F] [Fintype I] [Fintype J]
  {n k T L : ℕ}

/-- A bound on scalar polynomials implies the functional list hypothesis
for the actual Vandermonde generator after an arbitrary relabeling of the
coefficient coordinates and arbitrary puncturing of the row domain. -/
theorem list_on_slots (bound : Scalar F n k T L) (hk : 0 < k)
    (e : Fin k ≃ J) (domain : Fin n ↪ F) (slot : I ↪ Fin n) :
    ListBound F (generator e (fun i => domain (slot i))) T L := by
  intro y
  let D := generator e (fun i => domain (slot i))
  let S := (maps F (J → F) F).filter (fun x => T ≤ (supp D y x).card)
  let P := fun x : (J → F) →ₗ[F] F => CodeRS.poly (x.comp (relabel e))
  have hinj : Function.Injective P := by
    intro x z h
    have eq := CodeRS.injective h
    apply LinearMap.ext
    intro v
    obtain ⟨w,rfl⟩ := onto e v
    exact LinearMap.congr_fun eq w
  let full := Function.extend slot y (0 : Fin n → F)
  change S.card ≤ L
  rw [← card_image_of_injective S hinj]
  apply bound domain full
  intro f hf
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hf
  constructor
  · have d : (P x).natDegree < k :=
      (CodeRS.degree _).trans_lt (Nat.sub_lt hk (by decide))
    exact lt_of_le_of_lt degree_le_natDegree (Nat.cast_lt.mpr d)
  · have sub : ↑((supp D y x).map slot) ⊆
        {i : Fin n | (P x).eval (domain i) = full i} := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
      change (P x).eval (domain (slot i)) = full (slot i)
      rw [show P x = CodeRS.poly (x.comp (relabel e)) from rfl, CodeRS.evaluate]
      exact (mem_supp.mp hi).trans (slot.injective.extend_apply y 0 i).symm
    have hcount := Set.ncard_le_ncard sub
    rw [Set.ncard_coe_finset, card_map] at hcount
    exact (mem_filter.mp hx).2.trans hcount

theorem hybrid_list (h : FirstOrder51 F) {p : ℕ} [CharP F p]
    (hp : p = 2013265921 ∨ p = 2130706433)
    (e : Fin 16384 ≃ J) (slot : I ↪ Fin 65536) :
    ListBound F (generator e (fun i => points F hp (slot i))) 30920 8999889007802 :=
  list_on_slots (scalar h hp) (by decide +kernel) e (points F hp) slot

end CST2.HybridDKT
#print axioms CST2.HybridDKT.list_on_slots
#print axioms CST2.HybridDKT.hybrid_list
