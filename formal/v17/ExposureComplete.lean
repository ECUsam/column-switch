import LimbCutoff
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.Sigma

/-! Complete successful rejection-sampling fibers to a product bijection.
The auxiliary X coordinate supplies the common denominator. Failed runs
can occupy any remaining slots. All stopping prefixes share one map. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.ExposureComplete
open LimbProduct LimbSampling
set_option maxHeartbeats 2800000
set_option maxRecDepth 6800

variable {Ω X : Type} [Fintype Ω] [Fintype X]

def fiber (good : Ω → Option X) (x : X) : Finset Ω :=
  univ.filter fun w => good w = some x

abbrev Positions (good : Ω → Option X) :=
  (x : X) × (↥(fiber good x) × X)

def original (good : Ω → Option X) (i : Positions good) : X × Ω := (i.2.2,i.2.1.val)

omit [Fintype X] in
theorem original_inj (good : Ω → Option X) : Function.Injective (original good) := by
  rintro ⟨x,⟨w,h⟩,a⟩ ⟨y,⟨u,g⟩,b⟩ e
  change (a,w) = (b,u) at e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  have eq : x = y := Option.some.inj ((mem_filter.mp h).2.symm.trans (mem_filter.mp g).2)
  subst y
  rfl

theorem complete (good : Ω → Option X)
    (bound : ∀ x, (univ.filter (fun w => good w = some x)).card * Fintype.card X ≤
      Fintype.card Ω) :
    ∃ e : (Ω × X) ≃ X × Ω, ∀ w a x, good w = some x → (e (w,a)).1 = x := by
  have small (x : X) : Nonempty ((↥(fiber good x) × X) ↪ Ω) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_prod,Fintype.card_coe]
    exact bound x
  let emb := fun x => Classical.choice (small x)
  let packed : Positions good → X × Ω := fun i => (i.1,emb i.1 i.2)
  have inj : Function.Injective packed := by
    rintro ⟨x,a⟩ ⟨y,b⟩ e
    change (x,emb x a) = (y,emb y b) at e
    have eq := (Prod.mk.inj e).1
    subst y
    have et := (emb x).injective (Prod.mk.inj e).2
    subst b
    rfl
  obtain ⟨σ,hs⟩ := Equiv.Perm.exists_extending_pair (original good) packed (original_inj good) inj
  refine ⟨(Equiv.prodComm _ _).trans σ,?_⟩
  intro w a x h
  have hw : w ∈ fiber good x := mem_filter.mpr ⟨mem_univ _,h⟩
  exact congrArg Prod.fst (hs ⟨x,⟨w,hw⟩,a⟩)

variable {W : Type} [Fintype W] [Nonempty W] [Nonempty X]

theorem capacity (p : Schedule W X) (n : ℕ) (x : X) :
    (univ.filter (fun w => run n (program p) w = some x)).card * Fintype.card X ≤
      Fintype.card (Fin n → W) := by
  have h := LimbCutoff.any_prefix p (fun w => run n (program p) w = some x)
    (fun y => y = x) (fun w hw => ⟨n,le_rfl,x,hw,rfl⟩)
  have single : univ.filter (fun y => y = x) = {x} := by ext; simp
  rw [ProductAverage.prob,ProductAverage.prob,single,card_singleton,
      div_le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos),
      Nat.cast_one,one_mul,← Nat.cast_mul] at h
  have hh := (Nat.cast_le (α := ℚ)).mp h
  refine le_trans (le_of_eq ?_) hh
  apply congrArg (fun s : Finset (Fin n → W) => s.card * Fintype.card X)
  ext w
  simp only [mem_filter]

theorem schedule (p : Schedule W X) (n : ℕ) :
    ∃ e : ((Fin n → W) × X) ≃ X × (Fin n → W), ∀ w a k (hk : k ≤ n) x,
      run k (program p) (LimbCutoff.take hk w) = some x → (e (w,a)).1 = x := by
  obtain ⟨e,he⟩ := complete (run n (program p)) (capacity p n)
  exact ⟨e,fun w a _ hk x hx => he w a x (LimbCutoff.extend hk w _ x hx)⟩

end CST2.ExposureComplete
#print axioms CST2.ExposureComplete.original_inj
#print axioms CST2.ExposureComplete.complete
#print axioms CST2.ExposureComplete.capacity
#print axioms CST2.ExposureComplete.schedule
