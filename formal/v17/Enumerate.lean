import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! Ordinary-rank enumeration in Appendix A.3. First fix positions of
an ordinary basis, then fix the points in those positions. The remaining
positions all lie in one ordinary span, even if the ambient table admits
multiple near messages for the same challenge. -/
open Finset Module
open scoped Classical
noncomputable section
namespace CST2.Enumerate
set_option maxHeartbeats 750000

variable {P V : Type} [AddCommGroup V] {j : ℕ}

def coords (w : Fin j → P) (s : Finset (Fin j)) : s → P := fun i => w i

theorem basis_positions (E : Type) [Field E] [Module E V] (v : P → V)
    (w : Fin j → P) {d : ℕ}
    (hd : finrank E (Submodule.span E (Set.range (v ∘ w))) = d) :
    ∃ s ∈ powersetCard d (univ : Finset (Fin j)),
      Submodule.span E (Set.range (v ∘ w)) =
        Submodule.span E (Set.range (v ∘ coords w s)) := by
  obtain ⟨κ,a,ha,hsp,hli⟩ := exists_linearIndependent' E (v ∘ w)
  let _ : Fintype κ := Fintype.ofInjective a ha
  let s := univ.image a
  have hs : s.card = d := by
    rw [show s = univ.image a from rfl, card_image_of_injective _ ha, card_univ,
      ← finrank_span_eq_card hli, hsp, hd]
  refine ⟨s, mem_powersetCard.mpr ⟨subset_univ _,hs⟩, ?_⟩
  have he : Set.range ((v ∘ w) ∘ a) = Set.range (v ∘ coords w s) := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨⟨a i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩,rfl⟩
    · rintro ⟨⟨i,hi⟩,rfl⟩
      obtain ⟨k,_,rfl⟩ := mem_image.mp hi
      exact ⟨k,rfl⟩
  rw [← he, hsp]

variable [Fintype P]

def hull (E : Type) [Field E] [Module E V] (v : P → V) (w : Fin j → P) : Finset P :=
  univ.filter fun x => v x ∈ Submodule.span E (Set.range (v ∘ w))

@[simp] theorem mem_hull {E : Type} [Field E] [Module E V] {v : P → V}
    {w : Fin j → P} {x : P} : x ∈ hull E v w ↔
    v x ∈ Submodule.span E (Set.range (v ∘ w)) := by simp [hull]

def cell (E : Type) [Field E] [Module E V] (v : P → V) (B : Finset (Fin j → P))
    (s : Finset (Fin j)) (f : s → P) : Finset (Fin j → P) :=
  B.filter fun w => coords w s = f ∧ Submodule.span E (Set.range (v ∘ w)) =
    Submodule.span E (Set.range (v ∘ f))

theorem cell_bound (E : Type) [Field E] [Module E V] (v : P → V)
    (B : Finset (Fin j → P)) (s : Finset (Fin j)) (f : s → P)
    (C : ℚ) (hc : 0 ≤ C) (hext : ∀ w ∈ B, ((hull E v w).card : ℚ) ≤ C) :
    ((cell E v B s f).card : ℚ) ≤ C^(j-s.card) := by
  let A := cell E v B s f
  change (A.card : ℚ) ≤ _
  by_cases hn : A.Nonempty
  · obtain ⟨w,hw⟩ := hn
    have hw' := mem_filter.mp hw
    have hm (z : A) (i : Fin j) : z.val i ∈ hull E v w := by
      apply mem_hull.mpr
      rw [hw'.2.2, ← (mem_filter.mp z.property).2.2]
      exact Submodule.subset_span ⟨i,rfl⟩
    let encode : A → (↥(sᶜ : Finset (Fin j)) → ↥(hull E v w)) :=
      fun z i => ⟨z.val i,hm z i⟩
    have hi : Function.Injective encode := by
      intro z z' he
      apply Subtype.ext
      funext i
      by_cases his : i ∈ s
      · have h := ((mem_filter.mp z.property).2.1).trans (mem_filter.mp z'.property).2.1.symm
        exact congrFun h ⟨i,his⟩
      · exact congrArg Subtype.val (congrFun he ⟨i,mem_compl.mpr his⟩)
    have hb := Fintype.card_le_of_injective encode hi
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe,
      card_compl, Fintype.card_fin] at hb
    have hq : (A.card : ℚ) ≤ ((hull E v w).card : ℚ)^(j-s.card) := by
      rw [← Nat.cast_pow]
      exact Nat.cast_le.mpr hb
    exact hq.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (hext w hw'.1) _)
  · rw [not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.cast_zero]
    exact pow_nonneg hc _


/-- Enumerate basis values for a fixed set of positions. -/
theorem strip_bound (E : Type) [Field E] [Module E V] (v : P → V)
    (B : Finset (Fin j → P)) (s : Finset (Fin j)) (C : ℚ) (hc : 0 ≤ C)
    (hext : ∀ w ∈ B, ((hull E v w).card : ℚ) ≤ C) :
    ((univ.biUnion (cell E v B s)).card : ℚ) ≤
      (Fintype.card P : ℚ)^s.card * C^(j-s.card) := by
  apply le_trans (Nat.cast_le.mpr card_biUnion_le)
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _ : s → P, C^(j-s.card) :=
      sum_le_sum fun f _ => cell_bound E v B s f C hc hext
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun,
      Fintype.card_coe, Nat.cast_pow]

/-- Rank-d ordered witnesses. The hull bound is needed only at witnesses
actually in B. The estimate works for rational values of C. -/
theorem bound (E : Type) [Field E] [Module E V] (v : P → V) (j d : ℕ)
    (B : Finset (Fin j → P))
    (h : ∀ w ∈ B, finrank E (Submodule.span E (Set.range (v ∘ w))) = d)
    (C : ℚ) (hc : 0 ≤ C)
    (hext : ∀ w ∈ B, ((hull E v w).card : ℚ) ≤ C) :
    (B.card : ℚ) ≤ (j.choose d : ℚ) * (Fintype.card P : ℚ)^d * C^(j-d) := by
  let S := powersetCard d (univ : Finset (Fin j))
  let A := fun s : Finset (Fin j) => univ.biUnion (cell E v B s)
  have hs : B ⊆ S.biUnion A := by
    intro w hw
    obtain ⟨s,hs,hspan⟩ := basis_positions E v w (h w hw)
    exact mem_biUnion.mpr ⟨s,hs,mem_biUnion.mpr ⟨coords w s,mem_univ _,
      mem_filter.mpr ⟨hw,rfl,hspan⟩⟩⟩
  apply le_trans (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le))
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _s ∈ S, (Fintype.card P : ℚ)^d * C^(j-d) := by
      apply sum_le_sum
      intro s hs'
      have hh := strip_bound E v B s C hc hext
      rw [(mem_powersetCard.mp hs').2] at hh
      exact hh
    _ = _ := by
      unfold S
      rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_assoc]

end CST2.Enumerate
#print axioms CST2.Enumerate.basis_positions
#print axioms CST2.Enumerate.mem_hull
#print axioms CST2.Enumerate.cell_bound
#print axioms CST2.Enumerate.strip_bound
#print axioms CST2.Enumerate.bound
