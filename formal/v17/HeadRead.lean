import TensorProfile
import ExposureMap

/-! First table read for the two three-table profiles. A single physical
address embedding selects the rows used by the tail as well as those
read from the sampled matrix. A b-bit column coordinate denotes its
ordinary binary integer, high bit first. At b = 14 all columns are used;
smaller widths take the initial segment and discard the remaining slots. -/
open scoped Classical
noncomputable section
namespace CST2.HeadRead
open Tensor Lift Coordinates RecordGeometry CST2.Bind Head
open TensorProfile PathOpening
set_option maxHeartbeats 2800000
set_option maxRecDepth 9500

variable {b : ℕ}

/-- The first bit carries the largest power of two. -/
def index (width : 2^b ≤ 16384) : Word Bool b ↪ Fin 16384 where
  toFun t := Fin.castLE width (TensorOrder.time (ExposureMatrix.clear b) t)
  inj' := (Fin.castLE_injective width).comp (TensorOrder.permutation (ExposureMatrix.clear b)).1

theorem first (width : 2^(b+1) ≤ 16384) (bit : Bool) (t : Word Bool b) :
    (index width (bit,t)).val =
      (if bit = false then 0 else 2^b) + TensorOrder.rank (ExposureMatrix.clear b) t :=
  rfl

theorem all (width : 2^14 ≤ 16384) : Function.Surjective (index width) := by
  intro j
  obtain ⟨t,ht⟩ := (TensorOrder.permutation (ExposureMatrix.clear 14)).2
    (⟨j.val,j.isLt⟩ : Fin (2^14))
  exact ⟨t,Fin.ext (congrArg Fin.val ht)⟩

def project (F : Type) [Field F] (width : 2^b ≤ 16384) :
    (Fin 16384 → F) →ₗ[F] (Word Bool b → F) where
  toFun x t := x (index width t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem onto (F : Type) [Field F] (width : 2^b ≤ 16384) :
    Function.Surjective (project F width) := by
  intro x
  exact ⟨Function.extend (index width) x (fun _ => 0),
    funext fun i => (index width).injective.extend_apply x (fun _ => 0) i⟩

def selected {F : Type} [Field F] {v : ℕ} (G : Fin 65536 → Fin 16384 → F)
    (width : 2^b ≤ 16384) (addr : Fin v ↪ Fin 65536) (i : Fin v) :=
  project F width (G (addr i))

/-- The visible symbols, challenges, claims and tail are residual data.
There is no separate input for the head columns or the list parameters. -/
structure Input (F L C : Type) [Field F] [Field L] [Algebra F L]
    [Fintype L] [Fintype C] (a b : ℕ)
    (G : Fin 65536 → Fin 16384 → F) (T : ℕ) where
  width : 2^b ≤ 16384
  visible : ℕ
  addr : Fin visible ↪ Fin 65536
  Y : Fin visible → Word Bool a → F
  z : Word L a × Word L b
  v : L
  q₀ : Claim F L a b
  q : C → Claim F L a b
  w : Draw L C a
  star : C
  val : Word Bool a → L
  view : FinishHead.View F L C a b
  answer : L
  count : ℕ
  tail : ProtocolPath.Path L (FinishHead.state (selected G width addr) Y q₀ q w addr) T count

variable {F L C : Type} [Field F] [Field L] [Algebra F L] [Fintype L] [Fintype C]
  {a T : ℕ} {G : Fin 65536 → Fin 16384 → F} (r : Input F L C a b G T)

def read : Transcript F L C a b where
  visible := r.visible
  n := 65536
  T := T
  L := 2530
  m := 7*2^53
  addr := r.addr
  D := selected G r.width r.addr
  Y := r.Y
  z := r.z
  v := r.v
  q₀ := r.q₀
  q := r.q
  w := r.w
  star := r.star
  val := r.val
  view := r.view
  answer := r.answer
  count := r.count
  tail := r.tail

def columns : Columns (read r) G T where
  threshold := rfl
  limit := rfl
  addr := r.addr
  basis := project F r.width
  onto := onto F r.width
  atRow _ := rfl

theorem coordinate (i : Fin r.visible) (t : Word Bool b) :
    (read r).D i t = G (r.addr i) (index r.width t) := rfl

theorem agreement (u : Family) (p : ℕ) (ht : T = (profile u p).head.T) :
    (read r).T = (profile u p).head.T ∧
    (read r).n = (profile u p).head.n ∧
    (read r).L = (profile u p).head.L ∧
    ((read r).m : ℚ) = WorkNumbers.m (profile u p) := by
  refine ⟨ht,?_,?_,?_⟩
  · cases u <;> rfl
  · cases u <;> rfl
  · change ((7*2^53 : ℕ) : ℚ) = _
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat]
    cases u <;> rfl

theorem setup [Fintype F] (hl : CodeProject.scalarList G T 2530) (hq : 2530 < Fintype.card F) :
    setupOK (read r) :=
  RawProfile.valid (TensorProfile.head (columns r) hl hq)

end CST2.HeadRead
#print axioms CST2.HeadRead.first
#print axioms CST2.HeadRead.all
#print axioms CST2.HeadRead.onto
#print axioms CST2.HeadRead.coordinate
#print axioms CST2.HeadRead.agreement
#print axioms CST2.HeadRead.setup
