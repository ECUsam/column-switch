import CodeRank
import RankFilter
import HonestRun
import HybridJohnsonDomain
import StreamUnion

/-! Scalar RS mixtures act on the full extension via the algebra map.
The same fixed public row evaluates every component. A distance bound
therefore holds simultaneously for every observed support and mask. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.V16Rank
open Tensor HonestRun CodeRank CodeProject ProductAverage
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000

variable {F : Type} [Field F] (K : Type) [Field K] [Algebra F K]
  {k b n Z : ℕ} (e : Fin k ≃ Word Bool b) (D : Fin n → Fin k → F)

def lift (i : Fin n) : Vec K b →ₗ[K] K where
  toFun x := encode D (x ∘ e) i
  map_add' x y := by
    simp only [encode, Function.comp_apply, Pi.add_apply, smul_add, sum_add_distrib]
  map_smul' a x := by
    simp only [encode, Function.comp_apply, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact sum_congr rfl fun _ _ => smul_comm _ _ _

theorem row (i : Fin n) (x : Vec K b) :
    lift K e D i x = ∑ j, algebraMap F K (D i j) * x (e j) := by
  change encode D (x ∘ e) i = _
  simp only [encode,Function.comp_apply,Algebra.smul_def]

variable [Fintype F] [Fintype K]

theorem lift_dist (h : scalarZeros D Z) : RankFilter.Dist (lift K e D) Z := by
  intro S hs a b' same
  obtain ⟨g,hg⟩ := vector_rank (U:=K) h S hs
  have eq : rows D K S (a ∘ e) = rows D K S (b' ∘ e) := funext fun i => same i i.property
  have h' : (g.comp (rows D K S)) (a ∘ e) = (g.comp (rows D K S)) (b' ∘ e) :=
    congrArg g eq
  rw [hg] at h'
  funext j
  obtain ⟨i,rfl⟩ := e.surjective j
  exact congrFun h' i

section Subdomains
variable {p : ℕ} [CharP F p]

def points (F : Type) [Field F] (p s n : ℕ) (i : Fin n) : F :=
  HybridJohnson.root F p ^ (s*i.val)

omit [Fintype F] in
theorem injective {s : ℕ} (hp : p = 2013265921 ∨ p = 2130706433)
    (sn : s*n = 65536) : Function.Injective (points F p s n) := by
  have pos : 0 < s := Nat.pos_of_ne_zero fun hs => by simp [hs] at sn
  let addr : Fin n → Fin 65536 := fun i =>
    ⟨s*i.val,(Nat.mul_lt_mul_of_pos_left i.isLt pos).trans_eq sn⟩
  intro i j hij
  have same : addr i = addr j := HybridJohnson.injective F p hp hij
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left pos (congrArg Fin.val same))

end Subdomains

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

theorem combine {A B C : Ω → Prop} {u v : ℚ} (a : prob A ≤ u) (b : prob B ≤ v)
    (h : ∀ w, C w → A w ∨ B w) : prob C ≤ u + v := by
  have bridge := StreamUnion.cover_three C A B (fun _ => False) (Classical.arbitrary Ω)
    (fun w hc => (h w hc).imp_right Or.inl)
  have empty : prob (fun _ : Ω => False) = 0 := by simp [prob]
  rw [empty,add_zero] at bridge
  exact bridge.trans (add_le_add a b)

end CST2.V16Rank
