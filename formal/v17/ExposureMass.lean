import ExposureRule

/-! Translate-uniform fibers imply exact full-space atom masses.
For any nonzero direction, each possible output has at most a 1/q
share of its history cell. No comparison is made after selecting the
witnessing output. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.ExposureMass
open ExposureLocal Filtration SetupExposure
set_option maxHeartbeats 1700000
set_option maxRecDepth 6900

variable {Ω V F : Type} [Fintype Ω] [Field F] [AddCommGroup V] [Module F V]
    {R : Setoid Ω} {z : Ω → V} {W : Submodule F V}

theorem supported (h : Uniform R z W) {x y : Ω} (hy : R.r x y) :
    z y - z x ∈ W := by
  obtain ⟨m,hm⟩ := h x
  by_contra hn
  have hc := hm (z y)
  rw [ite_eq_right hn] at hc
  have he : y ∈ (fiber R x).filter (fun u => z u = z y) :=
    mem_filter.mpr ⟨mem_fiber.mpr hy,rfl⟩
  exact (card_pos.mpr ⟨y,he⟩).ne' hc

variable [Fintype V]

theorem mass_full (h : Uniform R z (⊤ : Submodule F V)) (x : Ω) (v : V)
    [DecidableEq V] :
    (∑ y ∈ (fiber R x).filter (fun y => z y = v), weight Ω y) =
      (∑ y ∈ fiber R x, weight Ω y) * (1/(Fintype.card V:ℚ)) := by
  obtain ⟨m,hm⟩ := h x
  have hn (u : V) : ((fiber R x).filter (fun y => z y = u)).card = m := by
    have he := hm u
    rw [ite_eq_left (Submodule.mem_top)] at he
    convert he using 2
    ext y
    simp
  have hc : (fiber R x).card = Fintype.card V * m := by
    rw [card_eq_sum_card_fiberwise (f := z) (t := univ)
      (s := fiber R x) (fun _ _ => mem_univ _)]
    simp only [hn,sum_const,card_univ,smul_eq_mul]
  have hp : 0 < (Fintype.card V:ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold weight
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,hn,hc,Nat.cast_mul]
  rw [mul_assoc (Fintype.card V:ℚ),mul_comm (Fintype.card V:ℚ),
    mul_one_div _ (Fintype.card V:ℚ), mul_div_cancel_right₀ _ hp.ne']

variable [Fintype F]

omit [Fintype V] in
theorem many (h : Uniform R z W) (hb : W ≠ ⊥) (x : Ω) :
    ∃ m : ℕ, Fintype.card F * m ≤ (fiber R x).card ∧
      ∀ v, ((fiber R x).filter (fun y => z y = v)).card ≤ m := by
  obtain ⟨m,hm⟩ := h x
  have ex : ∃ d ∈ W, d ≠ 0 := by
    by_contra hn
    exact hb (bot_unique (fun d hd => (show d = 0 from by
      by_contra he
      exact hn ⟨d,hd,he⟩)))
  obtain ⟨d,hd,hn⟩ := ex
  let f (u : F) := u • d + z x
  have hi : Function.Injective f := by
    intro a b he
    have hsm : a • d = b • d := add_right_cancel he
    by_contra hne
    have h0 : (a-b) • d = 0 := by rw [sub_smul,hsm,sub_self]
    have he' := congrArg (fun v : V => (a-b)⁻¹ • v) h0
    simp only [← mul_smul,inv_mul_cancel₀ (sub_ne_zero.mpr hne),one_smul,smul_zero] at he'
    exact hn he'
  let T : Finset V := univ.image f
  have hit (v : V) (hv : v ∈ T) :
      ((fiber R x).filter (fun y => z y = v)).card = m := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp hv
    have hmem : f a - z x ∈ W := by rw [show f a = a • d + z x from rfl,add_sub_cancel_right]; exact W.smul_mem a hd
    exact (hm _).trans (ite_eq_left hmem)
  refine ⟨m,?_,fun v => (hm v).trans_le (by split <;> simp)⟩
  have hs : ∑ v ∈ T, ((fiber R x).filter (fun y => z y = v)).card = Fintype.card F * m := by
    rw [sum_congr rfl hit,sum_const,smul_eq_mul,show T = univ.image f from rfl,
      card_image_of_injective _ hi,card_univ]
  rw [← hs]
  refine le_trans (le_of_eq ?_) ((sum_card_fiberwise_eq_card_filter (fiber R x) T z).trans_le
    (card_filter_le _ _))
  refine sum_congr rfl fun v _ => ?_
  congr 1

omit [Fintype V] in
theorem atom (h : Uniform R z W) (hb : W ≠ ⊥) (x : Ω) (v : V)
    (s : Finset Ω) (hs : ∀ y ∈ s, R.r x y ∧ z y = v) :
    (∑ y ∈ s, weight Ω y) ≤ (∑ y ∈ fiber R x, weight Ω y) * (1/(Fintype.card F:ℚ)) := by
  obtain ⟨m,hm,hc⟩ := many h hb x
  have le : s.card ≤ m := le_trans (card_le_card (fun y hy => mem_filter.mpr
    ⟨mem_fiber.mpr (hs y hy).1,(hs y hy).2⟩)) (hc v)
  have hk : (Fintype.card F:ℚ) * s.card ≤ ((fiber R x).card:ℚ) := by
    exact_mod_cast (Nat.mul_le_mul_left (Fintype.card F) le).trans hm
  have hp : 0 < (Fintype.card F:ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold weight
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one_div _ (Fintype.card F:ℚ)]
  apply (le_div_iff₀ hp).mpr
  rw [mul_comm _ (Fintype.card F:ℚ),← mul_assoc]
  exact mul_le_mul_of_nonneg_right hk (div_nonneg zero_le_one (Nat.cast_nonneg _))

end CST2.ExposureMass
#print axioms CST2.ExposureMass.supported
#print axioms CST2.ExposureMass.mass_full
#print axioms CST2.ExposureMass.many
#print axioms CST2.ExposureMass.atom
