import ExposureSeed
import ExposureCells
import ExposureScalar
import DenseRows
import BlockColumns

/-! E.2--E.3. Flatten the tensor addresses in the all-false order and
the message by blocks, with the coefficient index varying fastest.
Rows are images of the standard basis under the sampled encoder. -/
open Finset Module
open scoped Classical
noncomputable section
namespace CST2.ExposureMatrix
open Tensor ExposureSeed
set_option maxHeartbeats 2600000
set_option maxRecDepth 6400

variable {k len b m n : ℕ}

def clear : (n : ℕ) → Word Bool n
  | 0 => ()
  | n+1 => (false,clear n)

def addresses (hl : len = m * 2^n) : Fin len ≃ Fin m × Word Bool n :=
  (finCongr hl).trans (ExposureHistory.slot m (clear n))

def cells (hk : k = b * 2^n) : Fin k ≃ Word Bool n × Fin b :=
  (finCongr (hk.trans (Nat.mul_comm _ _))).trans
    (finProdFinEquiv.symm.trans (Equiv.prodCongr
      (Equiv.ofBijective _ (TensorOrder.permutation (clear n))).symm (Equiv.refl _)))

def input (F : Type) [Field F] (hk : k = b * 2^n) :
    (Fin k → F) ≃ₗ[F] Message F b n where
  toFun x i j := x ((cells hk).symm (i,j))
  invFun v t := v (cells hk t).1 (cells hk t).2
  left_inv x := by funext t; simp
  right_inv v := by funext i j; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {F V W : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

theorem map_tensor (p : V →ₗ[F] W) (x : Word Bool n → V) (a : Word Bool n) :
    p (TensorImage.encode x a) = TensorImage.encode (fun j => p (x j)) a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,a⟩ := a
    change p (TensorImage.encode (TensorImage.child x b) a) =
      TensorImage.encode (TensorImage.child (fun j => p (x j)) b) a
    rw [ih]
    congr 1
    funext j
    cases b <;> simp [TensorImage.child,TensorGate.gate]

theorem map_seed (p : V →ₗ[F] W) (x : Message V b n) (w : Seed F b m n)
    (a : Fin m × Word Bool n) :
    p (encode x w a) = encode (fun i j => p (x i j)) w a := by
  unfold encode
  rw [map_tensor]
  congr 1
  funext i
  change p (∑ j, w a.1 i j • x i j) = ∑ j, w a.1 i j • p (x i j)
  rw [map_sum]
  exact sum_congr rfl fun _ _ => map_smul _ _ _

variable (w : Seed F b m n) (hk : k = b * 2^n) (hl : len = m * 2^n)

def linear : Message F b n →ₗ[F] (Fin m × Word Bool n → F) where
  toFun x := encode x w
  map_add' x y := by
    funext a
    change encode (x+y) w a = encode x w a + encode y w a
    unfold encode
    rw [← TensorUniform.add]
    congr 1
    funext i
    change (∑ j, w a.1 i j • (x i j+y i j)) =
      (∑ j, w a.1 i j • x i j) + (∑ j, w a.1 i j • y i j)
    simp only [smul_add,sum_add_distrib]
  map_smul' r x := by
    funext a
    exact (map_seed (r • LinearMap.id : F →ₗ[F] F) x w a).symm

def A : Fin len → Fin k → F :=
  BlockColumns.matrix ((linear w).comp (input F hk).toLinearMap) (addresses hl)

theorem eval (x : Fin k → F) (i : Fin len) :
    CodeProject.encode (A w hk hl) x i = encode (input F hk x) w (addresses hl i) :=
  BlockColumns.eval ((linear w).comp (input F hk).toLinearMap) (addresses hl) x i

theorem nonzero {x : Fin k → F} (hx : x ≠ 0) : input F hk x ≠ 0 :=
  fun h => hx ((input F hk).injective (h.trans (map_zero _).symm))

theorem source_zero (x : Fin k → F) (i : Fin len)
    (h : i ∈ univ.filter fun j => CodeProject.encode (A w hk hl) x j = 0) :
    CodeProject.encode (A w hk hl) x i = 0 := (mem_filter.mp h).2

theorem zero [DecidableEq F] {Z : ℕ}
    (hz : ∀ x : Message F b n, x ≠ 0 → ExposureScalar.zeros (encode x w) ≤ Z) :
    DenseRows.zeroCap (A w hk hl) Z := by
  intro x hx
  have hn := hz (input F hk x) (nonzero hk hx)
  unfold ExposureScalar.zeros at hn
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one] at hn
  refine le_trans (card_le_card_of_injOn (addresses hl) ?_ (addresses hl).injective.injOn) hn
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,(eval w hk hl x i).symm.trans (source_zero w hk hl x i hi)⟩

end CST2.ExposureMatrix
#print axioms CST2.ExposureMatrix.map_tensor
#print axioms CST2.ExposureMatrix.map_seed
#print axioms CST2.ExposureMatrix.eval
#print axioms CST2.ExposureMatrix.nonzero
#print axioms CST2.ExposureMatrix.source_zero
#print axioms CST2.ExposureMatrix.zero
