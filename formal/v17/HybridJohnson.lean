import CodeRS

/-!
Pairwise scalar head for the alternative Hybrid schedules.
The ordinary real-valued Johnson calculation gives 16,385. Rounding
the column counts to integers rules out equality, even for arbitrary
subsets of the agreement sets. This file handles the actual linear
observers used by the dual-anchor experiment.
-/
open Finset
open scoped Classical
noncomputable section
namespace CST2.HybridJohnson
set_option maxHeartbeats 1600000

/-- The square function is bounded below by the secant through two
adjacent integers on integer inputs. -/
theorem adjacent (w : ℕ) : 16385 * w ≤ w ^ 2 + 8192 * 8193 := by
  by_cases h : w ≤ 8192
  · have c : w * 8193 + 8192 * w ≤ 8192 * 8193 + w*w := by
      have g := Nat.mul_le_mul_right (8193 - w) h
      rw [Nat.mul_sub, Nat.mul_sub] at g
      have hw : w*w ≤ w*8193 := Nat.mul_le_mul_left _ (by omega)
      have hh : 8192*w ≤ 8192*8193 := Nat.mul_le_mul_left _ (by omega)
      omega
    rw [sq]
    omega
  · have g := Nat.mul_le_mul_right (w - 8193) (show 8192 ≤ w by omega)
    rw [Nat.mul_sub, Nat.mul_sub] at g
    have hw : w*8193 ≤ w*w := Nat.mul_le_mul_left _ (by omega)
    have hh : 8192*8193 ≤ 8192*w := Nat.mul_le_mul_left _ (by omega)
    rw [sq]
    omega

variable {I V : Type} [Fintype I] [DecidableEq I]

/-- Finite count at the exact equality threshold of the moment bound. -/
theorem integer_cap (s : Finset V) (hit : V → Finset I) (hn : Fintype.card I ≤ 65536)
    (hh : ∀ v ∈ s, 32768 ≤ (hit v).card)
    (hp : ∀ v ∈ s, ∀ w ∈ s, v ≠ w → (hit v ∩ hit w).card ≤ 16383) :
    s.card < 16385 := by
  by_contra! h
  obtain ⟨t, hts, ht⟩ := exists_subset_card_eq h
  obtain ⟨r, hr, hc⟩ := CodeJohnson.trim t hit (fun v hv => hh v (hts hv))
  have hd (v : V) (hv : v ∈ t) (w : V) (hw : w ∈ t) (hne : v ≠ w) :
      (r v ∩ r w).card ≤ 16383 := by
    refine le_trans (card_le_card ?_) (hp v (hts hv) w (hts hw) hne)
    intro i hi
    obtain ⟨ha,hb⟩ := mem_inter.mp hi
    exact mem_inter.mpr ⟨hr v ha,hr w hb⟩
  have lower := sum_le_sum (s := (univ : Finset I))
    (fun i _ => adjacent (CodeJohnson.weight t r i))
  rw [← mul_sum, CodeJohnson.first t r hc, sum_add_distrib, sum_const, card_univ,
    nsmul_eq_mul, Nat.cast_id] at lower
  have upper := CodeJohnson.second_le t r hc hd (by decide +kernel)
  have bad := lower.trans (Nat.add_le_add upper (Nat.mul_le_mul_right _ hn))
  rw [ht] at bad
  exact (by decide +kernel : ¬ (16385 * (16385 * 32768) ≤
    16385 * (16385 * 16383 + (32768 - 16383)) + 65536 * (8192 * 8193))) bad

variable {F J : Type} [Field F] {k : ℕ}

/-- An arbitrary ordering of the column coordinates. -/
def relabel (e : Fin k ≃ J) : (Fin k → F) →ₗ[F] (J → F) where
  toFun v j := v (e.symm j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem onto (e : Fin k ≃ J) : Function.Surjective (relabel (F := F) e) := by
  intro v
  refine ⟨fun i => v (e i), ?_⟩
  funext j
  exact congrArg v (e.apply_symm_apply j)

def generator (e : Fin k ≃ J) (α : I → F) (i : I) : J → F :=
  relabel e (CodeRS.column k (α i))

theorem pairwise (e : Fin k ≃ J) (α : I → F) (hα : Function.Injective α)
    (y : I → F) (x x' : (J → F) →ₗ[F] F) (hne : x ≠ x') :
    (supp (generator e α) y x ∩ supp (generator e α) y x').card ≤ k-1 := by
  have h : x.comp (relabel e) ≠ x'.comp (relabel e) := by
    intro eq
    apply hne
    apply LinearMap.ext
    intro z
    obtain ⟨v,rfl⟩ := onto e z
    exact LinearMap.congr_fun eq v
  refine le_trans (card_le_card ?_) (CodeRS.distance α hα h)
  intro i hi
  obtain ⟨hx,hx'⟩ := mem_inter.mp hi
  exact mem_filter.mpr ⟨mem_univ _, (mem_supp.mp hx).trans (mem_supp.mp hx').symm⟩

end CST2.HybridJohnson
#print axioms CST2.HybridJohnson.adjacent
#print axioms CST2.HybridJohnson.integer_cap
#print axioms CST2.HybridJohnson.onto
#print axioms CST2.HybridJohnson.pairwise
