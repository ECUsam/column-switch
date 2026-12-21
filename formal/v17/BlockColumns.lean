import BlockIndex
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-! Canonical coordinates for the six-layer Block head. A message is
split into contiguous halves at every layer. The low bit of each output
slot selects the side of the last gate. Rows are the images of the
standard basis under the actual sampled linear code. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.BlockColumns
open BlockDistribution BlockMoment Tensor
set_option maxHeartbeats 6500000
set_option maxRecDepth 9500

def bit : Fin 2 ≃ Bool where
  toFun i := decide (i.val = 1)
  invFun b := if b then 1 else 0
  left_inv i := by
    apply Fin.ext
    by_cases h : i.val = 1 <;> simp [h]
    omega
  right_inv b := by cases b <;> decide

def extend {J : Type} {n : ℕ} (e : Fin n ≃ J) : Fin (n*2) ≃ J × Bool :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr e bit)

def index : Fin 262144 ≃ Output (Fin 4096) :=
  extend (extend (extend (extend (extend (extend (Equiv.refl (Fin 4096)))))))

variable {F : Type} [Field F]

def halves (n : ℕ) :
    (Fin (n+n) → F) ≃ₗ[F] ((Fin n → F) × (Fin n → F)) where
  toFun x := (fun i => x (Fin.castAdd n i), fun j => x (Fin.natAdd n j))
  invFun p := Fin.append p.1 p.2
  left_inv _ := Fin.append_castAdd_natAdd
  right_inv p := Prod.ext (funext (Fin.append_left p.1 p.2)) (funext (Fin.append_right p.1 p.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def double {M : Type} [AddCommGroup M] [Module F M] {n : ℕ}
    (e : (Fin n → F) ≃ₗ[F] M) : (Fin (n+n) → F) ≃ₗ[F] M × M :=
  (halves n).trans (e.prodCongr e)

def input {M : Type} [AddCommGroup M] [Module F M] (base : (Fin 512 → F) ≃ₗ[F] M) :
    (Fin 32768 → F) ≃ₗ[F] BlockIndex.Message M :=
  double (double (double (double (double (double base)))))

section Matrix
variable {O : Type} {n k : ℕ} (G : (Fin k → F) →ₗ[F] (O → F)) (slot : Fin n ≃ O)

def matrix (i : Fin n) (j : Fin k) := G (Pi.single j 1) (slot i)

theorem eval (x : Fin k → F) (i : Fin n) :
    CodeProject.encode (matrix G slot) x i = G x (slot i) := by
  have e : (∑ j, x j • (Pi.single j 1 : Fin k → F)) = x := by
    funext t
    simp [Pi.single_apply]
  have h := congrArg G e.symm
  rw [map_sum] at h
  refine Eq.trans ?_ (congrFun h (slot i)).symm
  have he (v : Fin k → O → F) :
      (∑ j, v j) (slot i) = ∑ j, v j (slot i) :=
    map_sum (LinearMap.proj (R := F) (φ := fun _ : O => F) (slot i)) v univ
  rw [CodeProject.encode,he]
  apply sum_congr rfl
  intro j _
  rw [map_smul,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]
  rfl

end Matrix

section Generic
variable {M : Type} [AddCommGroup M] [Module F M]
  (C : M →ₗ[F] (Fin 4096 → F)) (w : BlockIndex.Slopes F (Fin 4096))
  (base : (Fin 512 → F) ≃ₗ[F] M)

def columns : Fin 262144 → Fin 32768 → F :=
  matrix ((code C w).comp (input base).toLinearMap) index

theorem encode (x : Fin 32768 → F) (i : Fin 262144) :
    CodeProject.encode (columns C w base) x i = code C w (input base x) (index i) :=
  eval ((code C w).comp (input base).toLinearMap) index x i

variable [Fintype F]
abbrev Clear {J M : Type} [Fintype J] [AddCommGroup M] [Module F M]
    (G : M →ₗ[F] (J → F)) (v : BlockIndex.Slopes F J) :=
  ¬violates (code G) 36930 v

theorem valid (safe : Clear C w) : CodeProject.scalarList (columns C w base) 98424 2455 :=
  BlockIndex.scalar C w (columns C w base) (input base) index (encode C w base) safe

end Generic

variable (C : (Fin 512 → F) →ₗ[F] (Fin 4096 → F)) (w : BlockIndex.Slopes F (Fin 4096))

def A : Fin 262144 → Fin 32768 → F := columns C w (LinearEquiv.refl F (Fin 512 → F))

variable [Fintype F]
theorem scalar (safe : Clear C w) : CodeProject.scalarList (A C w) 98424 2455 :=
  valid C w (LinearEquiv.refl F (Fin 512 → F)) safe

theorem head {K B : Type} [Field K] [Algebra F K] [Fintype K] [Fintype B] {a b : ℕ}
    (safe : Clear C w) (o : PathOpening.Transcript F K B a b) (ht : o.T = 98424)
    (hl : o.L = 2455) (hq : o.L < Fintype.card F) (visible : Fin o.visible ↪ Fin 262144)
    (transform : (Fin 32768 → F) →ₗ[F] (Word Bool b → F))
    (hs : Function.Surjective transform) (cols : ∀ j, o.D j = transform (A C w (visible j))) :
    RawProfile.Head o := by
  refine RawProfile.Head.generated (A C w) ?_ hq visible transform hs cols
  rw [ht,hl]
  exact scalar C w safe

end CST2.BlockColumns
#print axioms CST2.BlockColumns.eval
#print axioms CST2.BlockColumns.encode
#print axioms CST2.BlockColumns.valid
#print axioms CST2.BlockColumns.scalar
#print axioms CST2.BlockColumns.head
