import ExposureSeed
import Projection

/-! Appendix E.2. Each nonzero plane block has one or two slots.
In rank one record a slope, with one further value for the vertical
line. Rank two needs two coordinate vectors. -/
open Module Finset
open scoped Classical
noncomputable section
namespace CST2.ExposureRank
open ExposureSeed
set_option maxHeartbeats 2500000

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] {b : ℕ}

theorem range_le (c : F) (x : Fin b → V) :
    LinearMap.range (dot (F:=F) (c • x)) ≤ LinearMap.range (dot (F:=F) x) := by
  intro y hy
  obtain ⟨u,rfl⟩ := LinearMap.mem_range.mp hy
  refine LinearMap.mem_range.mpr ⟨c • u,?_⟩
  change ∑ i, (c • u) i • x i = ∑ i, u i • (c • x) i
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply,Pi.smul_apply,smul_smul,smul_eq_mul,mul_comm]

theorem range_smul {c : F} (hc : c ≠ 0) (x : Fin b → V) :
    LinearMap.range (dot (F:=F) (c • x)) = LinearMap.range (dot (F:=F) x) := by
  refine le_antisymm (range_le c x) ?_
  have h := range_le c⁻¹ (c • x)
  rwa [inv_smul_smul₀ hc] at h

def rank (x : Fin b → F × F) :=
  finrank F (LinearMap.range (dot (F:=F) x))

theorem rank_le (x : Fin b → F × F) : rank x ≤ 2 := by
  unfold rank
  refine (Submodule.finrank_le _).trans ?_
  rw [finrank_prod,finrank_self]

theorem rank_zero (x : Fin b → F × F) (h : rank x = 0) : x = 0 := by
  have hz : LinearMap.range (dot (F:=F) x) = ⊥ := Submodule.finrank_eq_zero.mp h
  funext j
  have hv : x j ∈ LinearMap.range (dot (F:=F) x) :=
    LinearMap.mem_range.mpr ⟨_,atBasis (F:=F) x j⟩
  rw [hz,Submodule.mem_bot] at hv
  exact hv

theorem on_line (x : Fin b → F × F) (h : rank x = 1) :
    ∃ v : F × F, v ≠ 0 ∧ ∀ j, ∃ a : F, a • v = x j := by
  let U := LinearMap.range (dot (F:=F) x)
  have hn : U ≠ ⊥ := by
    intro he
    have hz : rank x = 0 := Submodule.finrank_eq_zero.mpr he
    omega
  obtain ⟨v,hv,hne⟩ := (Submodule.ne_bot_iff U).mp hn
  have eq : Submodule.span F ({v} : Set (F × F)) = U :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem v U).mpr hv)
      ((finrank_span_singleton hne).trans h.symm)
  refine ⟨v,hne,fun j => Submodule.mem_span_singleton.mp ?_⟩
  rw [eq]
  exact LinearMap.mem_range.mpr ⟨_,atBasis (F:=F) x j⟩

abbrev Atom (F : Type) (b : ℕ) := Option F × (Fin b → F)

def decode : Option (Atom F b) → Fin b → F × F
  | none, _ => 0
  | some (none,u), j => (0,u j)
  | some (some m,u), j => (u j,m * u j)

theorem line_code (x : Fin b → F × F) (h : rank x = 1) :
    ∃ t : Atom F b, ∀ j, decode (some t) j = x j := by
  obtain ⟨v,_,hv⟩ := on_line x h
  by_cases hz : v.1 = 0
  · refine ⟨(none,fun j => (x j).2),?_⟩
    intro j
    obtain ⟨a,ha⟩ := hv j
    rw [decode,← ha]
    exact Prod.ext (by rw [Prod.smul_fst,hz,smul_zero]) rfl
  · refine ⟨(some (v.2/v.1),fun j => (x j).1),?_⟩
    intro j
    obtain ⟨a,ha⟩ := hv j
    rw [decode,← ha]
    refine Prod.ext rfl ?_
    change v.2/v.1 * (a • v).1 = (a • v).2
    rw [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,smul_eq_mul,mul_left_comm,div_mul_cancel₀ _ hz]

theorem compress (x : Fin b → F × F) :
    ∃ t : Bool → Option (Atom F b),
      (∑ i, if t i ≠ none then 1 else 0 : ℕ) = rank x ∧
      ∀ j, decode (t false) j + decode (t true) j = x j := by
  have hn := rank_le x
  have hc : rank x = 0 ∨ rank x = 1 ∨ rank x = 2 := by omega
  rcases hc with h|h|h
  · refine ⟨fun _ => none,?_,?_⟩
    · simp [h]
    · intro j
      rw [rank_zero x h]
      simp [decode]
  · obtain ⟨u,hu⟩ := line_code x h
    refine ⟨fun i => if i then none else some u,?_,?_⟩
    · simp [h]
    · intro j
      change decode (some u) j + 0 = x j
      rw [hu,add_zero]
  · refine ⟨fun i => some (if i then (none,fun j => (x j).2)
      else (some 0,fun j => (x j).1)),?_,?_⟩
    · simp [h]
    · intro j
      apply Prod.ext <;> simp [decode]

end CST2.ExposureRank
#print axioms CST2.ExposureRank.range_le
#print axioms CST2.ExposureRank.range_smul
#print axioms CST2.ExposureRank.rank_le
#print axioms CST2.ExposureRank.rank_zero
#print axioms CST2.ExposureRank.on_line
#print axioms CST2.ExposureRank.line_code
#print axioms CST2.ExposureRank.compress
