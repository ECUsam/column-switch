import ExposureAssembly
import ExposureHistory
import ExposureLabels
import ExposureOne
import ExposurePair

/-! An actual order-by-order finite experiment. Filtered cells,
dimensions, charges and the number of steps are computed here. Every
label uses the same physical seed space, including the one-mask case. -/
open Finset Module
open scoped Classical
noncomputable section
namespace CST2.ExposureScheme
open Tensor TensorCover TensorMoment SetupExposure ExposureAssembly
open ExposureHistory ExposureOrder ProductAverage ExposureLocal
set_option maxHeartbeats 3700000
set_option maxRecDepth 8400

variable {Ω I S F V : Type} [Fintype Ω] [Fintype I] [Fintype S] [Nonempty S]
  [Field F] [AddCommGroup S] [Module F S] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] {n m : ℕ}

def encoded (L : Word Bool n → S →ₗ[F] V) (w : Rows S m n)
    (a : Fin m × Word Bool n) := TensorImage.encode (fun j => L j (w a.1 j)) a.2

def Law (F V : Type) [Field F] [AddCommGroup V] [Module F V]
    (c : Submodule F V → V → ℕ) (β : ℚ) :=
  ∀ {W : Type} [Fintype W] (R : Setoid W) (z : W → V) (U : Submodule F V),
    Uniform R z U → Local (weight W) β R (fun y => c U (z y)) (finrank F U)

def buildRows (p : Table) (M : ℕ)
    (odd : (2:F) ≠ 0) (hm : p.m = m) (mask : Fin (p.ω M) → Word Bool n)
    (L : I → Word Bool n → S →ₗ[F] V)
    (U : I → Word Bool n → Submodule F V)
    (c : Submodule F V → V → ℕ)
    (hr : ∀ i j, LinearMap.range (L i j) = U i j)
    (rank : ∀ i, ∑ j, finrank F (U i j) = M)
    (law : Law F V c ((p.γ:ℚ)/p.q))
    (bad : Ω → Prop) (test : I → Ω → Prop) (target : I → Rows S m n → Prop)
    (count : Fintype.card I ≤ p.N.choose M * (p.a*p.q^p.b)^M)
    (scale : ∀ w, bad w → p.q-1 ≤ (TensorWitness.witnesses (ExposureLabels.indexed test) w).card)
    (transfer : ∑ i, prob (test i) ≤ (p.ρ:ℚ) * ∑ i, prob (target i))
    (detect : ∀ i x, target i x →
      ∃ j, p.u M ≤ cost (U i) c (encoded (L i) x) (mask j)) :
    Exposure p M bad := by
  let e := number (Rows S m n)
  refine ExposureAssembly.build p M (m*2^n) test target
    (fun i j => charge e (L i) (U i) c (mask j))
    bad count scale (fun i j => history e (L i) (mask j))
    (fun i j => dimension m (U i) (mask j))
    (fun i j => prior e (L i) (U i) c (mask j)) ?_ ?_ transfer ?_
  · exact fun i j => localBound e (L i) (U i) c _ odd (hr i) law (mask j)
  · intro i j
    rw [dims,rank,hm]
  · intro i x hx
    obtain ⟨j,hj⟩ := detect i (e x) hx
    refine ⟨j,?_⟩
    rw [sum_charge]
    exact hj

def masks (n r : ℕ) (h : r = 2^n) : Fin r ≃ Word Bool n :=
  (finCongr (h.trans (TensorMask.number n).symm)).trans (number _)

def chooseMask (n r : ℕ) : Fin r → Word Bool n :=
  if h : r = 2^n then masks n r h else fun _ =>
    (masks n (2^n) rfl) ⟨0,by positivity⟩

theorem allMasks {r : ℕ} (h : r = 2^n) (s : Word Bool n) :
    ∃ j, chooseMask n r j = s := by
  rw [chooseMask,dite_eq_left h]
  exact (masks n r h).surjective s

end CST2.ExposureScheme
#print axioms CST2.ExposureScheme.allMasks
