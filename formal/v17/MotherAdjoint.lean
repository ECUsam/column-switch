import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Transposing the mixed RS mother for a bilinear pairing.
Query positions and tap positions are distinct occurrences. Their
row indices and their destinations may coincide. No inverse root,
division or assumption on the multiplicative order is needed here. -/
namespace CST2.MotherAdjoint
open Matrix Finset

variable {F : Type} [CommSemiring F] {n k m d q : ℕ}

/-- The rectangular mother and the same-direction square transform. -/
def M (ω : F) (n k : ℕ) : Matrix (Fin n) (Fin k) F :=
  Matrix.of fun i j => ω ^ (i.val * j.val)

def forward (ω : F) (v : Fin n → F) := M ω n n *ᵥ v

def retain (hk : k ≤ n) (v : Fin n → F) : Fin k → F := fun j => v (Fin.castLE hk j)

theorem first_coordinates (ω : F) (hk : k ≤ n) (v : Fin n → F) :
    retain hk (forward ω v) = (M ω n k)ᵀ *ᵥ v := by
  funext j
  unfold retain forward
  rw [mulVec_apply_eq_sum,mulVec_apply_eq_sum]
  apply sum_congr rfl
  intro i _
  change ω ^ (j.val * i.val) * v i = ω ^ (i.val * j.val) * v i
  rw [Nat.mul_comm]

/-- Each occurrence contributes, even when two indices are equal. -/
def scatter (pick : Fin q → Fin m) (u : Fin q → F) (i : Fin m) :=
  ∑ j, if pick j = i then u j else 0

theorem scatter_pair (pick : Fin q → Fin m) (u : Fin q → F) (y : Fin m → F) :
    scatter pick u ⬝ᵥ y = ∑ j, u j * y (pick j) := by
  unfold dotProduct scatter
  simp_rw [sum_mul]
  rw [sum_comm]
  simp [ite_mul]

variable (tap : Fin m → Fin d → Fin n) (scale : Fin m → Fin d → F)
    (pick : Fin q → Fin m) (u : Fin q → F)

def S : Matrix (Fin m) (Fin n) F := Matrix.of fun r => scatter (tap r) (scale r)

theorem sampled (v : Fin n → F) (r : Fin m) :
    ((S tap scale) *ᵥ v) r = ∑ h, scale r h * v (tap r h) :=
  scatter_pair (tap r) (scale r) v

theorem encode (ω : F) (x : Fin k → F) (r : Fin m) :
    ((S tap scale * M ω n k) *ᵥ x) r =
      ∑ h, scale r h * ∑ j, ω ^ ((tap r h).val * j.val) * x j := by
  rw [← mulVec_mulVec,sampled]
  rfl

/-- A direct scatter over all query-tap pairs. -/
def fused (i : Fin n) :=
  ∑ j, ∑ h, if tap (pick j) h = i then u j * scale (pick j) h else 0

theorem scatter_transpose :
    fused tap scale pick u = (S tap scale)ᵀ *ᵥ scatter pick u := by
  funext i
  rw [mulVec_apply,dotProduct_comm,scatter_pair]
  change _ = ∑ j, u j * scatter (tap (pick j)) (scale (pick j)) i
  simp only [fused,scatter,mul_sum,mul_ite,mul_zero]

/-- In-place addition modeled with a functional update. The index
list can contain duplicate entries, and the initial buffer is arbitrary. -/
def accumulate {A : Type} (dst : A → Fin n) (val : A → F) (xs : List A) (v : Fin n → F) :=
  xs.foldl (fun z a => Function.update z (dst a) (z (dst a) + val a)) v

theorem accumulate_apply {A : Type} (dst : A → Fin n) (val : A → F) (xs : List A)
    (v : Fin n → F) (i : Fin n) :
    accumulate dst val xs v i =
      v i + (xs.map fun a => if dst a = i then val a else 0).sum := by
  induction xs generalizing v with
  | nil => simp [accumulate]
  | cons a xs ih =>
    change accumulate dst val xs (Function.update v (dst a) (v (dst a) + val a)) i = _
    rw [ih,List.map_cons,List.sum_cons]
    by_cases eq : dst a = i
    · simp [eq,add_assoc]
    · simp [eq,Function.update_of_ne (Ne.symm eq)]

def loop (order : List (Fin q × Fin d)) :=
  accumulate (fun z => tap (pick z.1) z.2) (fun z => u z.1 * scale (pick z.1) z.2)
    order (fun _ => 0)

/-- Only the pairs of loop counters need to be enumerated once.
Neither the selected rows nor the tap values need to be distinct. -/
theorem loop_eq (order : List (Fin q × Fin d)) (once : order.Nodup)
    (total : order.toFinset = univ) :
    loop tap scale pick u order = fused tap scale pick u := by
  funext i
  rw [loop,accumulate_apply,zero_add,← List.sum_toFinset _ once,total,Fintype.sum_prod_type]
  rfl

def verifier (ω : F) (hk : k ≤ n) :=
  retain hk (forward ω (fused tap scale pick u))

theorem transpose (ω : F) (hk : k ≤ n) :
    verifier tap scale pick u ω hk =
      (S tap scale * M ω n k)ᵀ *ᵥ scatter pick u := by
  rw [verifier,first_coordinates,scatter_transpose,Matrix.transpose_mul,mulVec_mulVec]

theorem pairing (ω : F) (hk : k ≤ n) (x : Fin k → F) :
    x ⬝ᵥ verifier tap scale pick u ω hk =
      ∑ j, u j * ((S tap scale * M ω n k) *ᵥ x) (pick j) := by
  rw [transpose,dotProduct_transpose_mulVec,scatter_pair]

theorem loop_pairing (order : List (Fin q × Fin d)) (once : order.Nodup)
    (total : order.toFinset = univ) (ω : F) (hk : k ≤ n) (x : Fin k → F) :
    x ⬝ᵥ retain hk (forward ω (loop tap scale pick u order)) =
      ∑ j, u j * ∑ h, scale (pick j) h *
        ∑ b, ω ^ ((tap (pick j) h).val * b.val) * x b := by
  rw [loop_eq tap scale pick u order once total]
  change x ⬝ᵥ verifier tap scale pick u ω hk = _
  rw [pairing]
  exact sum_congr rfl (fun j _ => congrArg (u j * ·) (encode tap scale ω x (pick j)))

theorem stride16 (ω : F) (j : ℕ) :
    (ω ^ 16) ^ (j / 16) * ω ^ (j % 16) = ω ^ j := by
  rw [← pow_mul,← pow_add,Nat.div_add_mod]

theorem compact (ω : F) (i : Fin n) (j : Fin k) :
    ((ω ^ i.val) ^ 16) ^ (j.val / 16) * (ω ^ i.val) ^ (j.val % 16) =
      M ω n k i j := by
  rw [stride16,← pow_mul]
  rfl

end CST2.MotherAdjoint
#print axioms CST2.MotherAdjoint.first_coordinates
#print axioms CST2.MotherAdjoint.scatter_pair
#print axioms CST2.MotherAdjoint.sampled
#print axioms CST2.MotherAdjoint.encode
#print axioms CST2.MotherAdjoint.scatter_transpose
#print axioms CST2.MotherAdjoint.accumulate_apply
#print axioms CST2.MotherAdjoint.loop_eq
#print axioms CST2.MotherAdjoint.transpose
#print axioms CST2.MotherAdjoint.pairing
#print axioms CST2.MotherAdjoint.loop_pairing
#print axioms CST2.MotherAdjoint.stride16
#print axioms CST2.MotherAdjoint.compact
