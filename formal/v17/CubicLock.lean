import Eliminate
import Seed
import ProductAverage
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Abel

/-! Appendix A.2, first key. On the frozen list the cubic coefficient
is a linear observation of H. Different candidates induce distinct
functionals, even in characteristic two. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.CubicLock

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V] {m R L : ℕ}
  (e : (Fin m → E) ≃ₗ[E] ((V →ₗ[E] E) × (V →ₗ[E] E)))

def key (z : Fin R → E) (x : V × V) : E :=
  let h := e (Eliminate.H m z)
  h.1 (x.1 - x.2) + h.2 (x.2 - (2:E) • x.1)

def delta (x y : V × V) : (Fin m → E) →ₗ[E] (Fin 1 → E) where
  toFun t _ := (e t).1 ((x.1 - x.2) - (y.1 - y.2)) +
    (e t).2 ((x.2 - (2:E) • x.1) - (y.2 - (2:E) • y.1))
  map_add' a b := by
    funext i
    simp only [map_add, Prod.fst_add, Prod.snd_add, LinearMap.add_apply, Pi.add_apply]
    abel
  map_smul' c a := by
    funext i
    simp only [map_smul, Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply, Pi.smul_apply,
      RingHom.id_apply, smul_add]

theorem onto {x y : V × V} (hne : x ≠ y) : Function.Surjective (delta e x y) := by
  let d₀ := (x.1 - x.2) - (y.1 - y.2)
  let d₁ := (x.2 - (2:E) • x.1) - (y.2 - (2:E) • y.1)
  have hd : d₀ ≠ 0 ∨ d₁ ≠ 0 := by
    by_contra! h
    apply hne
    have he : x.1 - y.1 = -(d₀ + d₁) := by
      simp only [d₀, d₁, two_smul]
      abel
    have hu : x.1 = y.1 := sub_eq_zero.mp (by rw [he, h.1, h.2, zero_add, neg_zero])
    have hv : x.1 - x.2 = y.1 - y.2 := sub_eq_zero.mp h.1
    rw [hu] at hv
    exact Prod.ext hu (sub_right_injective hv)
  intro b
  have hex : ∃ f g : V →ₗ[E] E, f d₀ + g d₁ = b 0 := by
    rcases hd with hd|hd
    · obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one E hd
      exact ⟨b 0 • f, 0, by simp [hf]⟩
    · obtain ⟨g,hg⟩ := Module.Projective.exists_dual_eq_one E hd
      exact ⟨0, b 0 • g, by simp [hg]⟩
  obtain ⟨f,g,hfg⟩ := hex
  refine ⟨e.symm (f,g), ?_⟩
  funext i
  change (e (e.symm (f,g))).1 d₀ + (e (e.symm (f,g))).2 d₁ = b i
  rw [e.apply_symm_apply, Subsingleton.elim i 0]
  exact hfg

theorem difference (x y : V × V) (z : Fin R → E) (i : Fin 1) :
    delta e x y (Eliminate.H m z) i = key e z x - key e z y := by
  simp only [delta, key, LinearMap.coe_mk, AddHom.coe_mk, map_sub]
  abel

variable [Fintype E]

theorem pair {x y : V × V} (hne : x ≠ y) (hR : 1 ≤ R)
    (dir : Eliminate.Direction E m R) :
    Fintype.card E * (univ.filter fun z : Fin R → E => key e z x = key e z y).card ≤
      (m+1) * Fintype.card (Fin R → E) := by
  have h := dir 1 le_rfl hR (delta e x y) (onto e hne) 0 0
  have hsub : (univ.filter fun z : Fin R → E => key e z x = key e z y).card ≤
      (univ.filter fun z : Fin R → E =>
        delta e x y (Eliminate.H m z) + (0 : (Fin R → E) →ₗ[E] (Fin 1 → E)) z = 0).card := by
    apply card_le_card
    intro z hz
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [LinearMap.zero_apply, add_zero]
    funext i
    exact (difference e x y z i).trans (sub_eq_zero.mpr (mem_filter.mp hz).2)
  have hc : Eliminate.cost (Fintype.card E) m 1 = ((m+1:ℕ):ℚ) / Fintype.card E := by
    simp [Eliminate.cost]
  rw [hc, div_mul_eq_mul_div] at h
  have hq := (le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mp
    ((Nat.cast_le.mpr hsub).trans h)
  rw [Nat.mul_comm]
  exact_mod_cast hq

theorem bound (S : Finset (V × V)) (hL : S.card ≤ L) (hR : 1 ≤ R)
    (dir : Eliminate.Direction E m R) :
    ProductAverage.prob (fun z : Fin R → E =>
      ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ key e z x = key e z y) ≤
    (L.choose 2 : ℚ) * ((m+1:ℕ):ℚ) / Fintype.card E := by
  have h := Seed.list_scaled (key (R := R) e) S (Fintype.card E)
    ((m+1) * Fintype.card (Fin R → E)) (fun _ _ _ _ hne => pair e hne hR dir)
  have hh := h.trans (Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 hL))
  rw [← Nat.mul_assoc, Nat.mul_comm (Fintype.card E)] at hh
  unfold ProductAverage.prob
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)]
  exact_mod_cast hh

end CST2.CubicLock
#print axioms CST2.CubicLock.onto
#print axioms CST2.CubicLock.difference
#print axioms CST2.CubicLock.pair
#print axioms CST2.CubicLock.bound
