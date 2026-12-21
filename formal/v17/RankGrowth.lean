import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-! Restriction ranks for the coordinate space and its extension by r. -/
open Module Finset
noncomputable section
namespace CST2.Growth

variable {E P : Type} [Field E]
  {W V : Submodule E (P → E)} {s u : Finset P} {r f : P → E}

def mult (r : P → E) : (P → E) →ₗ[E] (P → E) where
  toFun f x := r x * f x
  map_add' f g := by ext x; simp [mul_add]
  map_smul' a f := by ext x; simp [mul_left_comm]

def aug (r : P → E) (W : Submodule E (P → E)) := W ⊔ W.map (mult r)

def van (W : Submodule E (P → E)) (s : Finset P) : Submodule E (P → E) where
  carrier := {f | f ∈ W ∧ ∀ x ∈ s, f x = 0}
  zero_mem' := ⟨W.zero_mem, fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨hf,hf'⟩ ⟨hg,hg'⟩
    exact ⟨W.add_mem hf hg, fun x hx => by simp [hf' x hx, hg' x hx]⟩
  smul_mem' := by
    rintro a f ⟨hf,hf'⟩
    exact ⟨W.smul_mem a hf, fun x hx => by simp [hf' x hx]⟩

def rk (W : Submodule E (P → E)) (s : Finset P) := finrank E W - finrank E (van W s)

def gap (r : P → E) (W : Submodule E (P → E)) (s : Finset P) := rk (aug r W) s - rk W s

theorem van_mem : f ∈ van W s ↔ f ∈ W ∧ ∀ x ∈ s, f x = 0 := Iff.rfl

theorem le_aug (r : P → E) (W : Submodule E (P → E)) : W ≤ aug r W := le_sup_left

theorem van_le (W : Submodule E (P → E)) (s : Finset P) : van W s ≤ W :=
  fun _ hf => (van_mem.mp hf).1

theorem van_anti (W : Submodule E (P → E)) (hu : u ⊆ s) : van W s ≤ van W u :=
  fun _ hf => van_mem.mpr ⟨(van_mem.mp hf).1, fun x hx => (van_mem.mp hf).2 x (hu hx)⟩

theorem van_inf (h : W ≤ V) (s : Finset P) : W ⊓ van V s = van W s := by
  ext f
  exact ⟨fun hf => ⟨hf.1, (van_mem.mp hf.2).2⟩,
    fun hf => ⟨(van_mem.mp hf).1, van_mem.mpr ⟨h (van_mem.mp hf).1, (van_mem.mp hf).2⟩⟩⟩

theorem rk_le (W : Submodule E (P → E)) (s : Finset P) : rk W s ≤ finrank E W :=
  Nat.sub_le _ _

theorem rk_univ [Fintype P] (W : Submodule E (P → E)) : rk W univ = finrank E W := by
  have h : van W univ = ⊥ := by
    apply bot_unique
    intro f hf
    have he : f = 0 := funext fun x => (van_mem.mp hf).2 x (mem_univ _)
    rw [he]
    exact Submodule.zero_mem _
  rw [rk, h]
  simp

variable [Fintype P]

theorem rk_mono (W : Submodule E (P → E)) (hu : u ⊆ s) : rk W u ≤ rk W s :=
  Nat.sub_le_sub_left (Submodule.finrank_mono (van_anti W hu)) _

/-- The increase in restriction rank is the codimension of the vectors
in the larger space agreeing on s with a vector in the smaller space. -/
theorem rank_inc (h : W ≤ V) (s : Finset P) :
    (rk V s - rk W s) + finrank E (W ⊔ van V s : Submodule E (P → E)) = finrank E V := by
  have hd := Submodule.finrank_sup_add_finrank_inf_eq W (van V s)
  rw [van_inf h] at hd
  have hW := Submodule.finrank_mono (van_le W s)
  have hV := Submodule.finrank_mono (van_le V s)
  have hsup := Submodule.finrank_mono (sup_le h (van_le V s))
  unfold rk
  omega

theorem gap_mono (r : P → E) (W : Submodule E (P → E)) (hu : u ⊆ s) :
    gap r W u ≤ gap r W s := by
  have hs := rank_inc (le_aug r W) s
  have hu' := rank_inc (le_aug r W) u
  have hle := Submodule.finrank_mono (sup_le_sup (le_refl W) (van_anti (aug r W) hu))
  unfold gap
  omega

/-- Equality of restriction gaps forces equality of both agreement spaces. -/
theorem gap_agree (hu : u ⊆ s) (h : gap r W s ≤ gap r W u) :
    W ⊔ van (aug r W) s = W ⊔ van (aug r W) u := by
  apply Submodule.eq_of_le_of_finrank_le (sup_le_sup (le_refl W) (van_anti _ hu))
  have hs := rank_inc (le_aug r W) s
  have hu' := rank_inc (le_aug r W) u
  unfold gap at h
  omega

theorem gap_lift (hu : u ⊆ s) (h : gap r W s ≤ gap r W u) (hf : f ∈ van W u) :
    ∃ g ∈ van W u, ∀ x ∈ s, g x = r x * f x := by
  have hm : mult r f ∈ van (aug r W) u := by
    refine van_mem.mpr ⟨?_, fun x hx => ?_⟩
    · exact (le_sup_right : W.map (mult r) ≤ aug r W)
        (Submodule.mem_map.mpr ⟨f, (van_mem.mp hf).1, rfl⟩)
    · change r x * f x = 0
      rw [(van_mem.mp hf).2 x hx, mul_zero]
  have he : mult r f ∈ W ⊔ van (aug r W) s := by
    rw [gap_agree hu h]
    exact (le_sup_right : van (aug r W) u ≤ W ⊔ van (aug r W) u) hm
  obtain ⟨g,hg,k,hk,heq⟩ := Submodule.mem_sup.mp he
  have heq' : ∀ x ∈ s, g x = r x * f x := by
    intro x hx
    have hh : g x + k x = r x * f x := congrFun heq x
    rwa [(van_mem.mp hk).2 x hx, add_zero] at hh
  exact ⟨g, van_mem.mpr ⟨hg, fun x hx => by
    rw [heq' x (hu hx), (van_mem.mp hf).2 x hx, mul_zero]⟩, heq'⟩

theorem gap_zero_lift (h : gap r W s = 0) (hf : f ∈ W) :
    ∃ g ∈ W, ∀ x ∈ s, g x = r x * f x := by
  have h0 : gap r W s ≤ gap r W ∅ := h.le.trans (Nat.zero_le _)
  obtain ⟨g,hg,he⟩ := gap_lift (empty_subset s) h0 (van_mem.mpr ⟨hf, by simp⟩)
  exact ⟨g, (van_mem.mp hg).1, he⟩

end CST2.Growth
#print axioms CST2.Growth.van_mem
#print axioms CST2.Growth.le_aug
#print axioms CST2.Growth.van_le
#print axioms CST2.Growth.van_anti
#print axioms CST2.Growth.van_inf
#print axioms CST2.Growth.rk_le
#print axioms CST2.Growth.rk_univ
#print axioms CST2.Growth.rk_mono
#print axioms CST2.Growth.rank_inc
#print axioms CST2.Growth.gap_mono
#print axioms CST2.Growth.gap_agree
#print axioms CST2.Growth.gap_lift
#print axioms CST2.Growth.gap_zero_lift
