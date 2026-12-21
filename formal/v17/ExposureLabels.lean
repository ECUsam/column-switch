import TensorWitness
import Projection
import Mathlib.Data.Finset.Powerset

/-! Appendix E.2. Label actual arrays using the active slots of a
profile. Simultaneous nonzero scaling gives distinct witnesses even
when the event depends on the whole sampled setup. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.ExposureLabels
set_option maxHeartbeats 2500000

variable {R B I Ω : Type} [Fintype R] {a b q M : ℕ}

abbrev Slots (R : Type) [Fintype R] (M : ℕ) :=
  ↥((univ : Finset R).powersetCard M)

abbrev Packet (R B : Type) [Fintype R] (M : ℕ) :=
  Slots R M × (Fin M → B)

theorem count [Fintype I] [Fintype B]
    (encode : I → Packet R B M) (inj : Function.Injective encode)
    (cost : Fintype.card B ≤ a*q^b) :
    Fintype.card I ≤ (Fintype.card R).choose M * (a*q^b)^M := by
  refine le_trans (Fintype.card_le_of_injective encode inj) ?_
  rw [Fintype.card_prod,Fintype.card_coe,card_powersetCard,card_univ,
      Fintype.card_fun,Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cost _)

def listing (s : Slots R M) : Fin M ≃ ↥s.val :=
  (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (mem_powersetCard.mp s.property).2)).symm

def active (x : R → Option B) : Finset R := univ.filter fun i => x i ≠ none

abbrev Sparse (R B : Type) [Fintype R] (M : ℕ) :=
  {x : R → Option B // (active x).card = M}

def positions (x : Sparse R B M) : Slots R M :=
  ⟨active x.val,mem_powersetCard.mpr ⟨subset_univ _,x.property⟩⟩

def pack [Inhabited B] (x : Sparse R B M) : Packet R B M :=
  (positions x,fun j => (x.val (listing (positions x) j).val).getD default)

def unpack (p : Packet R B M) (i : R) : Option B :=
  if hi : i ∈ p.1.val then some (p.2 ((listing p.1).symm ⟨i,hi⟩)) else none

theorem unpack_pack [Inhabited B] (x : Sparse R B M) (i : R) :
    unpack (pack x) i = x.val i := by
  unfold unpack
  split
  · rename_i hi
    have hx : x.val i ≠ none := (mem_filter.mp hi).2
    let s := positions x
    let t : ↥s.val := ⟨i,hi⟩
    change some ((x.val (listing s ((listing s).symm t)).val).getD default) = _
    rw [(listing s).apply_symm_apply t]
    change some ((x.val i).getD default) = _
    cases he : x.val i with
    | none => exact (hx he).elim
    | some y => rfl
  · rename_i hi
    have he : x.val i = none :=
      Classical.byContradiction fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact he.symm

theorem pack_injective [Inhabited B] : Function.Injective (pack (R:=R) (B:=B) (M:=M)) := by
  intro x y h
  apply Subtype.ext
  funext i
  rw [← unpack_pack,← unpack_pack,h]

theorem sparse_count [Fintype I] [Fintype B] [Inhabited B]
    (code : I → Sparse R B M) (inj : Function.Injective code) (cost : Fintype.card B ≤ a*q^b) :
    Fintype.card I ≤ (Fintype.card R).choose M * (a*q^b)^M :=
  count (pack ∘ code) (pack_injective.comp inj) cost

section Scale
variable [Fintype I]

def indexed (test : I → Ω → Prop) (j : Fin (Fintype.card I)) : Ω → Prop :=
  test ((Fintype.equivFin I).symm j)

theorem sum_indexed {Y : Type} [AddCommMonoid Y] (f : I → Y) :
    ∑ j, f ((Fintype.equivFin I).symm j) = ∑ i, f i :=
  Fintype.sum_equiv (Fintype.equivFin I).symm _ _ (fun _ => rfl)

theorem scale (F : Type) [Field F] [Fintype F] {V : Type} [AddCommGroup V] [Module F V]
    (value : I → V) (test : I → Ω → Prop) (w : Ω)
    (found : ∃ i, value i ≠ 0 ∧ test i w)
    (closed : ∀ i, test i w → ∀ c : F, c ≠ 0 → ∃ j, value j = c • value i ∧ test j w) :
    Fintype.card F - 1 ≤ (TensorWitness.witnesses (indexed test) w).card := by
  obtain ⟨i,hi,hw⟩ := found
  have h (c : F) : ∃ j, c ≠ 0 → value j = c • value i ∧ test j w := by
    by_cases hc : c ≠ 0
    · obtain ⟨j,hj⟩ := closed i hw c hc
      exact ⟨j,fun _ => hj⟩
    · exact ⟨i,fun he => (hc he).elim⟩
  obtain ⟨j,hj⟩ := Classical.axiomOfChoice h
  rw [← card_univ,← card_erase_of_mem (mem_univ (0:F))]
  apply card_le_card_of_injOn (fun c => Fintype.equivFin I (j c))
  · intro c hc
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [indexed,Equiv.symm_apply_apply]
    exact (hj c (mem_erase.mp hc).1).2
  · intro c hc d hd he
    apply smul_left_injective F hi
    have eq := (Fintype.equivFin I).injective he
    exact (hj c (mem_erase.mp hc).1).1.symm.trans
      ((congrArg value eq).trans (hj d (mem_erase.mp hd).1).1)

end Scale

def support [Zero B] (x : R → B) : Finset R := univ.filter fun i => x i ≠ 0

abbrev Scalar (R F : Type) [Fintype R] [Field F] (b M : ℕ) :=
  {x : R → Fin b → F // (support x).card = M}

variable {F : Type} [Field F]

def scalarCode (x : Scalar R F b M) : Sparse R (Fin b → F) M :=
  ⟨fun i => if x.val i = 0 then none else some (x.val i), by
    refine Eq.trans ?_ x.property
    apply congrArg Finset.card
    ext i
    by_cases h : x.val i = 0 <;> simp [active,support,h]⟩

theorem scalar_inj : Function.Injective (scalarCode (R:=R) (F:=F) (b:=b) (M:=M)) := by
  intro x y h
  apply Subtype.ext
  funext i
  have he := congrFun (congrArg Subtype.val h) i
  by_cases hx : x.val i = 0 <;> by_cases hy : y.val i = 0 <;>
    simp [scalarCode,hx,hy] at he ⊢
  exact he

theorem scalar_count (R F : Type) [Fintype R] [Field F] [Fintype F] (b M : ℕ) :
    Fintype.card (Scalar R F b M) ≤ (Fintype.card R).choose M * (1*(Fintype.card F)^b)^M := by
  let _ : Inhabited (Fin b → F) := ⟨0⟩
  refine sparse_count scalarCode scalar_inj ?_
  rw [one_mul,Fintype.card_fun,Fintype.card_fin]

theorem support_smul (x : R → Fin b → F) {c : F} (hc : c ≠ 0) :
    support (c • x) = support x := by
  ext i
  simp [support,smul_eq_zero,hc]

theorem scalar_scale [Fintype F] (test : (R → Fin b → F) → Ω → Prop) (w : Ω)
    (found : ∃ x : Scalar R F b M, x.val ≠ 0 ∧ test x.val w)
    (closed : ∀ x, test x w → ∀ c : F, c ≠ 0 → test (c • x) w) :
    Fintype.card F - 1 ≤
      (TensorWitness.witnesses (indexed (fun x : Scalar R F b M => test x.val)) w).card := by
  refine scale F Subtype.val _ w found ?_
  intro x hx c hc
  exact ⟨⟨c • x.val,by rw [support_smul x.val hc,x.property]⟩,rfl,closed _ hx c hc⟩

end CST2.ExposureLabels
#print axioms CST2.ExposureLabels.count
#print axioms CST2.ExposureLabels.unpack_pack
#print axioms CST2.ExposureLabels.pack_injective
#print axioms CST2.ExposureLabels.sparse_count
#print axioms CST2.ExposureLabels.sum_indexed
#print axioms CST2.ExposureLabels.scale
#print axioms CST2.ExposureLabels.scalar_inj
#print axioms CST2.ExposureLabels.scalar_count
#print axioms CST2.ExposureLabels.support_smul
#print axioms CST2.ExposureLabels.scalar_scale
