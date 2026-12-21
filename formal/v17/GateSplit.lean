import GateCharge
import ProductAverage
import FreshKey

/-! Appendix B.3. Construct the fresh atom laws and the joint unknown-digest
charge by independently filling the suffix of a fixed history. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.GateCharge
open Filtration

variable {Ω : Type} [Fintype Ω] {C : ℕ} {ξ : ℚ}

section Product

variable {Y : Type} {R : Setoid Ω} {x : Ω} {v : Ω → Fin C}

/-- A product presentation of the continuations of a fixed history.
'put d r' fixes the answer d and fills in all other coordinates by r.
Only a finite bijection is required. The complement may vary by history. -/
structure Split (R : Setoid Ω) (x : Ω) (v : Ω → Fin C) (put : Fin C → Y → Ω) : Prop where
  read : ∀ d r, v (put d r) = d
  inj : ∀ d, Function.Injective (put d)
  completions : ∀ y, R.r x y ↔ ∃ r, put (v y) r = y

variable [Fintype Y] {put : Fin C → Y → Ω}

theorem fixed_fiber (sp : Split R x v put) (d : Fin C) :
    (fiber R x).filter (fun y => v y = d) = univ.image (put d) := by
  ext y
  rw [mem_filter,mem_fiber,sp.completions,mem_image]
  constructor
  · rintro ⟨⟨r,hr⟩,hd⟩
    exact ⟨r,mem_univ _,by rw [← hd,hr]⟩
  · rintro ⟨r,_,rfl⟩
    exact ⟨⟨r,by rw [sp.read]⟩,sp.read d r⟩

theorem fiber_card (sp : Split R x v put) :
    (fiber R x).card = C * Fintype.card Y := by
  let pair : Fin C × Y → Ω := fun z => put z.1 z.2
  have hi : Function.Injective pair := by
    rintro ⟨a,b⟩ ⟨d,e⟩ he
    change put a b = put d e at he
    have hd := (sp.read a b).symm.trans ((congrArg v he).trans (sp.read d e))
    subst d
    exact Prod.ext rfl (sp.inj a he)
  have eff : fiber R x = univ.image pair := by
    ext y
    rw [mem_fiber,sp.completions,mem_image]
    constructor
    · rintro ⟨r,hr⟩
      exact ⟨(v y,r),mem_univ _,hr⟩
    · rintro ⟨⟨d,r⟩,_,rfl⟩
      exact ⟨r,by simp only [pair,sp.read]⟩
  rw [eff,card_image_of_injective _ hi,card_univ,Fintype.card_prod,Fintype.card_fin]

/-- The 'uniformLabel' input follows directly from an independent digest slot. -/
theorem label_atom [Nonempty Y] (sp : Split R x v put) (d : Fin C) :
    avg R (ind fun y => v y = d) x ≤ 1 / C := by
  have hn : (Fintype.card Y : ℚ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have h : (∑ y ∈ fiber R x, ind (fun z => v z = d) y) =
      ((fiber R x).filter (fun y => v y = d)).card := by
    calc
      _ = ∑ _y ∈ (fiber R x).filter (fun y => v y = d), (1:ℚ) := by
        rw [sum_filter]
        apply sum_congr rfl
        intro y _
        by_cases h : v y = d <;> simp [ind,h]
      _ = _ := by simp
  rw [avg,h,fixed_fiber sp,card_image_of_injective _ (sp.inj d),card_univ,
    fiber_card sp,Nat.cast_mul]
  apply le_of_eq
  simpa only [one_mul] using (mul_div_mul_right (1:ℚ) (C:ℚ) hn)

/-- The low-word estimate also covers guesses outside the word domain.
Here the full slot can be presented as the low word times high bits and
the other remaining draws. -/
theorem low_atom [Nonempty Y] (sp : Split R x v put) (d : ℕ) :
    avg R (ind fun y => (v y).val = d) x ≤ 1 / C := by
  by_cases hd : d < C
  · have eq : (fun y => (v y).val = d) = (fun y => v y = ⟨d,hd⟩) := by
      ext
      exact ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
    rw [eq]
    exact label_atom sp _
  · refine le_trans ?_ (div_nonneg (by decide : (0:ℚ) ≤ 1) (Nat.cast_nonneg C))
    refine le_trans ?_ (avg_const R 0 x).le
    apply avg_mono
    intro y _
    have hn : (v y).val ≠ d := fun e => hd (e ▸ (v y).isLt)
    simp [ind,hn]

theorem fixed_law (sp : Split R x v put) (d : Fin C) (y : Ω)
    (hy : R.r x y) (hv : v y = d) (A : Ω → Prop) :
    avg (R ⊓ Setoid.ker v) (ind A) y = ProductAverage.prob (fun r => A (put d r)) := by
  have e : fiber (R ⊓ Setoid.ker v) y = univ.image (put d) := by
    rw [← fixed_fiber sp d]
    ext z
    rw [mem_filter,mem_fiber,mem_fiber]
    change R.r y z ∧ v y = v z ↔ R.r x z ∧ v z = d
    rw [hv]
    exact ⟨fun h => ⟨R.trans' hy h.1,h.2.symm⟩,
      fun h => ⟨R.trans' (R.symm' hy) h.1,h.2.symm⟩⟩
  rw [avg,e,sum_image (sp.inj d).injOn,card_image_of_injective _ (sp.inj d),
    card_univ,ProductAverage.prob]
  simp [ind]

/-- 'U' fills in unread predecessors privately. For each completion,
'B' is the post-gate stream. The local bound is required only at the
guessed digest d, and only on a single fresh post-key stream. -/
theorem guess_product {U B : Type} [Fintype U] [Fintype B] [Nonempty U] [Nonempty B]
    {fill : Fin C → U × B → Ω} (sp : Split R x v fill) (d : Fin C) (A : Ω → Prop)
    (forces : ∀ y, R.r x y → A y → v y = d)
    (localFee : ∀ u, ProductAverage.prob (fun b => A (fill d (u,b))) ≤ ξ) :
    Guess R x A C ξ := by
  refine ⟨R ⊓ Setoid.ker v,v,d,inf_le_left,fun _ _ h => h.2,label_atom sp d,forces,?_⟩
  intro y hy hv
  rw [fixed_law sp d y hy hv]
  exact ProductAverage.pointwise (Equiv.refl (U × B)) _ _ localFee

end Product


section Independent

open Function ProductAverage
variable {K : Type} [DecidableEq K] [Fintype K] {Y : K → Type}
  [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]
  {R : Setoid (∀ i, Y i)} {x : ∀ i, Y i} {k : K}

/-- An unread stream can be replaced arbitrarily without changing
membership in the current history. This condition concerns only the
current fiber, not the subsequent trace. -/
def Unread (R : Setoid (∀ i, Y i)) (x : ∀ i, Y i) (k : K) : Prop :=
  ∀ w b, R.r x (update w k b) ↔ R.r x w

/-- Marginalize every other stream, including unread predecessors. -/
theorem fresh_cost (hr : Unread R x k) (A : (∀ i, Y i) → Prop) (q : ℚ)
    (hc : ∀ w, R.r x w → prob (fun b => A (update w k b)) ≤ q) :
    avg R (ind A) x ≤ q := by
  have h := FreshKey.single k (R.r x) A (fun _ => q) hr hc
  have lhs : (∑ w, ind (fun u => R.r x u ∧ A u) w) =
      ∑ w ∈ fiber R x, ind A w := by
    rw [fiber,sum_filter]
    apply sum_congr rfl
    intro w _
    by_cases hw : R.r x w <;> simp [ind,hw]
  rw [lhs,← sum_filter,sum_const,nsmul_eq_mul] at h
  rw [avg,div_le_iff₀ (fiber_pos R x),mul_comm]
  exact h

variable {U : Type} [Fintype U] [Nonempty U] {word : (∀ i, Y i) → Fin C}

/-- Uniformly distributed digest projection. Taking U to be the high bits
gives the low-word distribution, taking U to be a singleton gives the
whole digest. The location of this key may depend on the current history. -/
theorem tape_atom (hr : Unread R x k) (e : Y k ≃ Fin C × U)
    (read : ∀ w, R.r x w → word w = (e (w k)).1) (d : Fin C) :
    avg R (ind fun w => word w = d) x ≤ 1 / C := by
  let _ : Nonempty (Fin C) := ⟨d⟩
  apply fresh_cost hr
  intro w hw
  apply average (e.trans (Equiv.prodComm _ _)) _ (fun _ => {d})
  · intro u b h
    have hb := read _ ((hr w (e.symm (b,u))).mpr hw)
    change word (update w k (e.symm (b,u))) = d at h
    rw [hb, update_self, Equiv.apply_symm_apply] at h
    exact mem_singleton.mpr h
  · intro _
    have hp : (C:ℚ) ≠ 0 := (Nat.cast_pos.mpr (Nat.zero_lt_of_lt d.isLt)).ne'
    rw [card_singleton,Nat.cast_one,Fintype.card_fin,div_mul_cancel₀ _ hp]

theorem tape_low (hr : Unread R x k) (e : Y k ≃ Fin C × U)
    (read : ∀ w, R.r x w → word w = (e (w k)).1) (d : ℕ) :
    avg R (ind fun w => (word w).val = d) x ≤ 1 / C := by
  by_cases hd : d < C
  · have eq : (fun w => (word w).val = d) = (fun w => word w = ⟨d,hd⟩) := by
      ext
      exact ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
    rw [eq]
    exact tape_atom hr e read _
  · refine le_trans ?_ (div_nonneg (by decide : (0:ℚ) ≤ 1) (Nat.cast_nonneg C))
    refine le_trans ?_ (avg_const R 0 x).le
    apply avg_mono
    intro y _
    have hn : (word y).val ≠ d := fun h => hd (h ▸ (word y).isLt)
    simp [ind,hn]

/-- The guessed challenge (or work digest) and the post-gate key are two
distinct unread coordinates of the same dependent tape. Reveal only the
guessed word, then resample the post-key coordinate. In particular there
is no assumption of independence between the guess and the failure event. -/
theorem tape_guess {j : K} (hk : Unread R x k) (hj : Unread R x j)
    (hne : k ≠ j) (e : Y k ≃ Fin C × U)
    (read : ∀ w, R.r x w → word w = (e (w k)).1)
    (d : Fin C) (A : (∀ i, Y i) → Prop)
    (forces : ∀ w, R.r x w → A w → word w = d)
    (fee : ∀ w, R.r x w → word w = d → prob (fun b => A (update w j b)) ≤ ξ) :
    Guess R x A C ξ := by
  refine ⟨R ⊓ Setoid.ker word,word,d,inf_le_left,fun _ _ h => h.2,
    tape_atom hk e read d,forces,?_⟩
  intro y hy hd
  have local_iff (w : ∀ i, Y i) :
      (R ⊓ Setoid.ker word).r y w ↔ R.r x w ∧ word w = d := by
    change R.r y w ∧ word y = word w ↔ R.r x w ∧ word w = d
    rw [hd]
    exact ⟨fun h => ⟨R.trans' hy h.1,h.2.symm⟩,
      fun h => ⟨R.trans' (R.symm' hy) h.1,h.2.symm⟩⟩
  have hu : Unread (R ⊓ Setoid.ker word) y j := by
    intro w b
    rw [local_iff,local_iff,hj w b]
    by_cases hw : R.r x w
    · rw [read _ ((hj w b).mpr hw),read w hw,update_of_ne hne]
    · simp [hw]
  apply fresh_cost hu
  intro w hw
  exact fee w ((local_iff w).mp hw).1 ((local_iff w).mp hw).2

end Independent

end CST2.GateCharge

#print axioms CST2.GateCharge.fixed_fiber
#print axioms CST2.GateCharge.fiber_card
#print axioms CST2.GateCharge.label_atom
#print axioms CST2.GateCharge.low_atom
#print axioms CST2.GateCharge.fixed_law
#print axioms CST2.GateCharge.guess_product
#print axioms CST2.GateCharge.fresh_cost
#print axioms CST2.GateCharge.tape_atom
#print axioms CST2.GateCharge.tape_low
#print axioms CST2.GateCharge.tape_guess
