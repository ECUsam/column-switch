import GoodCommon

/-!
Concrete Reed–Solomon instance of the power-multiplier theorem. Coefficient
vectors include leading zeros. A reply carries any proposed subset, so the
uniform statement covers all subsets of its true matches on the partial word.
-/
noncomputable section
open Finset Polynomial
namespace RationalSwitch.Good
open scoped Classical
variable {F : Type} [Field F] {n b l w r : ℕ} {x : Fin n → F} {S : Finset (Fin n)}

def pack {d : ℕ} (v : Fin d → F) : F[X] := ∑ j, C (v j) * X ^ j.val

theorem pack_coeff {d : ℕ} (v : Fin d → F) (j : Fin d) : (pack v).coeff j.val = v j := by
  simp [pack, Fin.val_inj]

theorem pack_nonzero {d : ℕ} {v : Fin d → F} (hv : v ≠ 0) : pack v ≠ 0 := by
  intro h
  apply hv
  funext j
  rw [← pack_coeff v j, h]
  simp

theorem pack_degree {d : ℕ} (v : Fin d → F) : (pack v).natDegree ≤ d - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_X_pow]
  omega

def rs (x : Fin n → F) (d : ℕ) : Encoder F n d where
  toFun v i := (pack v).eval (x i)
  map_add' v u := by
    funext i
    simp [pack, eval_finsetSum, add_mul, sum_add_distrib]
  map_smul' a v := by
    funext i
    simp [pack, eval_finsetSum, mul_sum, mul_assoc]

theorem rs_distance (hx : Function.Injective x) (hb : 0 < b) : Distance (rs x b) := by
  intro R hr v hv
  by_contra h
  apply pack_nonzero h
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun i : ↥R => x i.val)
    (fun _ _ e => Subtype.ext (hx e)) (fun i => hv _ i.property)
  rw [Fintype.card_coe]
  have := pack_degree v
  omega

/-- Row k at column i is U k i. -/
def word (U : Fin w → Fin n → F) : Encoder F n w :=
  (Matrix.of fun i k => U k i).mulVecLin

theorem word_single (U : Fin w → Fin n → F) (k : Fin w) :
    word U (Pi.single k 1) = U k := by
  funext i
  simp [word, Matrix.mulVec, dotProduct, Pi.single_apply]

def rsRows (x : Fin n → F) (U : Fin w → Fin n → F) (r : ℕ) (k : Fin w) : Encoder F n r where
  toFun f i := U k i * rs x r f i
  map_add' f g := by funext i; simp [mul_add]
  map_smul' a f := by funext i; simp [mul_left_comm]

theorem mixture_apply (U : Fin w → Fin n → F) (a : Fin w → F) (f : Fin r → F) (i : Fin n) :
    mixture (rsRows x U r) a f i = (pack f).eval (x i) * word U a i := by
  simp [mixture, LinearMap.sum_apply, rsRows, rs, word, Matrix.mulVec, dotProduct,
    mul_sum, mul_comm, mul_left_comm, mul_assoc]

/-- Evaluation formula for the actual power multiplier. -/
theorem powerWord_apply (U : Fin w → Fin n → F) (ω : Draw F r) (i : Fin n) :
    powerWord (rsRows x U r) ω i =
      ∑ j, ω.2 j * ∑ k, ω.1 j ^ k.val * (U k i * x i ^ j.val) := by
  simp [powerWord, rsRows, rs, pack, eval_finsetSum, Pi.single_apply]

def Common (b l : ℕ) (x : Fin n → F) (U : Fin w → Fin n → F) (S : Finset (Fin n)) : Prop :=
  ∃ D : F[X], D ≠ 0 ∧ D.natDegree ≤ l ∧ ∀ k, Represents b x S (U k) D

/-- No denominator means a base-field witness, without extending scalars. -/
theorem witness_of_no_common [Fintype F] (hx : Function.Injective x) (hb : 0 < b)
    (hs : b + 2*l ≤ S.card) (hp : l + 1 < Fintype.card F)
    (U : Fin w → Fin n → F) (h : ¬ Common b l x U S) :
    ∃ a, Independent (rs x b) (mixture (rsRows x U (l+1)) a) S := by
  by_contra! hn
  have hall : ∀ a, ∃ D, Admits b l x S (word U a) D := by
    intro a
    have ha := hn a
    unfold Independent at ha
    push Not at ha
    obtain ⟨f, g, he, hf⟩ := ha
    refine ⟨pack f, pack_nonzero hf, by simpa using pack_degree f, pack g, ?_, ?_⟩
    · have := pack_degree g
      omega
    intro i hi
    rw [← mixture_apply]
    exact he i hi
  obtain ⟨D, hd, hdeg, hrepr⟩ := common_denominator hx hs hp (word U) hall
  apply h
  exact ⟨D, hd, hdeg, fun k => by simpa only [word_single] using hrepr (Pi.single k 1)⟩

variable [Fintype F] {A : ℕ}

/-- Concrete instantiation for any first-reply format that defines a subset
of its actual matches. The partial word is fixed before the draw. -/
theorem rs_geometry {Reply : Type} {support : Draw F (l+1) → Reply → Finset (Fin n)}
    (hx : Function.Injective x) (hb : 0 < b) (hw : 0 < w) (hA : b + (l+1) ≤ A)
    (hs : b + 2*l ≤ A) (hp : l + 1 < Fintype.card F) (U : Fin w → Fin n → F)
    (hmatch : ∀ ω g, ∃ q : Fin b → F,
      ∀ i ∈ support ω g, powerWord (rsRows x U (l+1)) ω i = rs x b q i) :
    Geometry b (l+1) A w support (Common b l x U) :=
  geometry_of_witness hA hw (rs x b) (rsRows x U (l+1)) (rs_distance hx hb) hmatch
    (fun _ hsize => witness_of_no_common hx hb (hs.trans hsize) hp U)

abbrev SubsetReply (F : Type) (b n : ℕ) := (Fin b → F) × Finset (Fin n)

/-- Intersect the proposed subset, the partial domain and true matches. -/
def matchesOn (x : Fin n → F) (U : Fin w → Fin n → F) (domain : Finset (Fin n))
    (ω : Draw F r) (g : SubsetReply F b n) : Finset (Fin n) :=
  (g.2 ∩ domain).filter fun i => powerWord (rsRows x U r) ω i = rs x b g.1 i

/-- Every matching subset, even if selected after the entire power draw. -/
def AllSupports (b l A : ℕ) (x : Fin n → F) (U : Fin w → Fin n → F)
    (domain : Finset (Fin n)) (ω : Draw F (l+1)) : Prop :=
  ∀ (q : Fin b → F) (S : Finset (Fin n)), S ⊆ domain → A ≤ S.card →
    (∀ i ∈ S, powerWord (rsRows x U (l+1)) ω i = rs x b q i) → Common b l x U S

/-- Power-multiplier lemma over any finite field, with no geometry premise. -/
theorem rs_all_first_replies (hx : Function.Injective x) (hb : 0 < b) (hw : 0 < w)
    (hA : b + (l+1) ≤ A) (hs : b + 2*l ≤ A) (hp : l + 1 < Fintype.card F)
    (U : Fin w → Fin n → F) (domain : Finset (Fin n)) :
    (#{ω : Draw F (l+1) | ¬ AllSupports b l A x U domain ω} : ℚ) ≤
      (Nat.choose n (b + (l+1)) : ℚ) / Nat.choose (A - (l+1)) b *
        ((w : ℚ) / Fintype.card F) ^ (l+1) * Fintype.card (Draw F (l+1)) := by
  have H : Geometry b (l+1) A w (matchesOn (b := b) x U domain) (Common b l x U) :=
    rs_geometry hx hb hw hA hs hp U
      (fun _ g => ⟨g.1, fun _ hi => (mem_filter.mp hi).2⟩)
  apply allFirstReplies H
  intro ω hω
  have h := (mem_filter.mp hω).2
  unfold AllSupports at h
  push Not at h
  obtain ⟨q, S, hdom, hsize, hm, hnot⟩ := h
  have e : matchesOn x U domain ω (q, S) = S := by
    ext i
    simp only [matchesOn, mem_filter, mem_inter]
    exact ⟨fun hi => hi.1.1, fun hi => ⟨⟨hi, hdom hi⟩, hm _ hi⟩⟩
  exact ⟨(q, S), by rw [e]; exact hsize, by rw [e]; exact hnot⟩

end RationalSwitch.Good
