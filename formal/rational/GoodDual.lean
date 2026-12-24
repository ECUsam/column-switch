import GoodDistance

/-!
For a minimal bad support the code columns and witness columns together
form a basis. Projecting onto the witness coordinates in this basis provides
the dual checks directly, without choosing an interpolation formula.
-/
noncomputable section
open Finset Polynomial
namespace RationalSwitch.Good
open scoped Classical
variable {F : Type} [Field F] {n b r A w : ℕ}

private def restrictWord (R : Finset (Fin n)) : (Fin n → F) →ₗ[F] (↥R → F) :=
  LinearMap.pi fun x => LinearMap.proj x.val

/-- A syndrome map normalized on the selected witness. -/
theorem syndrome {code : Encoder F n b} {shifts : Encoder F n r} {R : Finset (Fin n)}
    (hd : Distance code) (hR : R.card = b + r) (h : Independent code shifts R) :
    ∃ L : Encoder F r n, (∀ f, L (shifts f) = f) ∧
      ∀ v g, (∀ x ∈ R, v x = code g x) → L v = 0 := by
  let P : (Fin n → F) →ₗ[F] (↥R → F) := restrictWord R
  let T := P.comp (code.coprod shifts)
  have hinj : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    rintro ⟨g, f⟩ hzero
    have he : ∀ x ∈ R, code g x + shifts f x = 0 := by
      intro x hx
      exact congrFun hzero ⟨x, hx⟩
    have hf : f = 0 := by
      apply h _ (-g)
      intro x hx
      rw [map_neg, Pi.neg_apply]
      exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans (he x hx))
    have hg : g = 0 := by
      apply hd R (by omega)
      intro x hx
      simpa [hf] using he x hx
    simp [hf, hg]
  have hsurj : Function.Surjective T := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hinj
    simp [Module.finrank_prod, hR]
  let e := LinearEquiv.ofBijective T ⟨hinj, hsurj⟩
  let Q : (↥R → F) →ₗ[F] (Fin r → F) :=
    (LinearMap.snd F (Fin b → F) (Fin r → F)).comp e.symm.toLinearMap
  have inv : ∀ g f, Q (P (code g + shifts f)) = f := by
    intro g f
    change (e.symm (e (g, f))).2 = f
    rw [LinearEquiv.symm_apply_apply]
  refine ⟨Q.comp P, fun f => ?_, fun v g hv => ?_⟩
  · simpa using inv 0 f
  · have hv' : P v = P (code g) := funext fun x => hv x.val x.property
    rw [LinearMap.comp_apply, hv']
    simpa using inv g 0

/-- The r shifts of a linear combination of the w rows. -/
def mixture (rows : Fin w → Encoder F n r) (a : Fin w → F) : Encoder F n r :=
  ∑ k, a k • rows k

/-- With zₖ(X) = ∑ⱼ ξⱼ δⱼᵏ Xʲ, this is the word ∑ₖ zₖ Uₖ. -/
def powerWord (rows : Fin w → Encoder F n r) (ω : Draw F r) : Fin n → F :=
  ∑ j, ω.2 j • ∑ k, ω.1 j ^ k.val • rows k (Pi.single j 1)

def syndromes (rows : Fin w → Encoder F n r) (L : Encoder F r n) : Checks F r :=
  Matrix.of fun i j => ∑ k, C (L (rows k (Pi.single j 1)) i) * X ^ k.val

theorem syndrome_degree (rows : Fin w → Encoder F n r) (L : Encoder F r n) (i j : Fin r) :
    (syndromes rows L i j).natDegree ≤ w - 1 := by
  unfold syndromes
  rw [Matrix.of_apply]
  apply natDegree_sum_le_of_forall_le
  intro k _
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_X_pow]
  omega

theorem syndrome_eval (rows : Fin w → Encoder F n r) (L : Encoder F r n) (ω : Draw F r) :
    (specialize (syndromes rows L) ω.1).mulVec ω.2 = L (powerWord rows ω) := by
  funext i
  simp [Matrix.mulVec, dotProduct, specialize, syndromes, powerWord, eval_finsetSum,
    map_sum]
  simp [mul_comm]

theorem syndrome_separates (rows : Fin w → Encoder F n r) (a : Fin w → F)
    (L : Encoder F r n) (h : ∀ f, L (mixture rows a f) = f) :
    Separates (syndromes rows L) := by
  refine ⟨id, Function.injective_id, fun f j hj => ?_⟩
  have hc : ∀ k : Fin w, ∑ i, L (rows k (Pi.single j 1)) i * f i = 0 := by
    intro k
    have hk := congrArg (fun p : F[X] => p.coeff k.val) hj
    simpa [paired, syndromes, finsetSum_coeff, coeff_mul_C, coeff_C_mul_X_pow,
      Fin.val_inj] using hk
  calc
    id f j = ∑ i, (Pi.single j 1 : Fin r → F) i * f i := by simp [Pi.single_apply]
    _ = ∑ i, L (mixture rows a (Pi.single j 1)) i * f i := by rw [h]
    _ = ∑ k, a k * ∑ i, L (rows k (Pi.single j 1)) i * f i := by
      simp [mixture, LinearMap.sum_apply, map_sum, sum_mul, mul_sum, mul_assoc]
      rw [sum_comm]
    _ = 0 := by simp [hc]

/-- Reduces every probabilistic and linear-algebraic premise in Geometry
to code distance, exact matching, and the simultaneous denominator step. -/
theorem geometry_of_witness {Reply : Type} {support : Draw F r → Reply → Finset (Fin n)}
    {common : Finset (Fin n) → Prop} (hA : b + r ≤ A) (hw : 0 < w)
    (code : Encoder F n b) (rows : Fin w → Encoder F n r) (hd : Distance code)
    (hmatch : ∀ ω g, ∃ q, ∀ x ∈ support ω g, powerWord rows ω x = code q x)
    (hwitness : ∀ S, A ≤ S.card → ¬ common S → ∃ a, Independent code (mixture rows a) S) :
    Geometry b r A w support common := by
  refine ⟨hA, hw, _, hwitness, witness_punctures hd (mixture rows), ?_⟩
  rintro R hR ⟨a, ha⟩
  obtain ⟨L, hL, hzero⟩ := syndrome hd hR ha
  refine ⟨syndromes rows L, syndrome_degree rows L, syndrome_separates rows a L hL, ?_⟩
  intro ω g hsub
  obtain ⟨q, hq⟩ := hmatch ω g
  rw [syndrome_eval]
  exact hzero _ q (fun x hx => hq x (hsub hx))

end RationalSwitch.Good
