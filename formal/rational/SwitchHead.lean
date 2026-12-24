import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.Ring

/-!
# The two-accumulator head and its transpose

The set Q indexes queries, so weights of repeated addresses add. N indexes
the entire second accumulator, including any positions removed by puncturing.
One can implement the sampled transpose without materializing a matrix.
-/

noncomputable section
namespace ColumnSwitch

variable {F K M N D Q R : Type} [Field F]

/-- The weights are on the left, the message is on the right. -/
def dot [Fintype K] (w x : K → F) : F := ∑ k, w k * x k

def Transposes [Fintype K] [Fintype N]
    (enc : (K → F) → N → F) (back : (N → F) → K → F) : Prop :=
  ∀ (w : N → F) (x : K → F), dot w (enc x) = dot (back w) x

theorem Transposes.chain [Fintype K] [Fintype M] [Fintype N]
    {a : (K → F) → M → F} {a' : (M → F) → K → F}
    {b : (M → F) → N → F} {b' : (N → F) → M → F}
    (ha : Transposes a a') (hb : Transposes b b') :
    Transposes (b ∘ a) (a' ∘ b') := by
  intro w x
  exact (hb w (a x)).trans (ha (b' w) x)

section Accumulation
variable [Fintype N] [LinearOrder N] [Fintype D] [Fintype K] [DecidableEq K]

def front (x : N → F) (i : N) : F := ∑ j, if j ≤ i then x j else 0

def rear (w : N → F) (j : N) : F := ∑ i, if j ≤ i then w i else 0

theorem front_rear : Transposes (front (N := N) (F := F)) rear := by
  intro w x
  simp only [dot, front, rear, Finset.mul_sum, Finset.sum_mul, mul_ite, ite_mul,
    mul_zero, zero_mul]
  exact Finset.sum_comm

def permute (s : Equiv.Perm N) (m : N → F) (x : N → F) (i : N) : F :=
  m i * x (s i)

def unpermute (s : Equiv.Perm N) (m : N → F) (w : N → F) (j : N) : F :=
  w (s.symm j) * m (s.symm j)

omit [LinearOrder N] in
theorem permute_unpermute (s : Equiv.Perm N) (m : N → F) :
    Transposes (permute s m) (unpermute s m) := by
  intro w x
  unfold dot
  rw [← Equiv.sum_comp s (fun j ↦ unpermute s m w j * x j)]
  simp [permute, unpermute, mul_assoc]

def expand (J : N → D → K) (a : N → D → F) (x : K → F) (i : N) : F :=
  ∑ l, a i l * x (J i l)

def scatter (J : N → D → K) (a : N → D → F) (w : N → F) (k : K) : F :=
  ∑ i, ∑ l, if J i l = k then w i * a i l else 0

omit [LinearOrder N] in
theorem expand_scatter (J : N → D → K) (a : N → D → F) :
    Transposes (expand J a) (scatter J a) := by
  intro w x
  simp only [dot, expand, scatter, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i _
  conv_rhs => rw [Finset.sum_comm]
  simp [ite_mul, mul_assoc]

/-- EAA has three taps per row in the sixfold profile. The Taylor path uses one. -/
def encode (J : N → D → K) (a : N → D → F) (s : Equiv.Perm N) (m : N → F) :=
  front ∘ permute s m ∘ front ∘ expand J a

def reversePass (J : N → D → K) (a : N → D → F) (s : Equiv.Perm N) (m : N → F) :=
  scatter J a ∘ rear ∘ unpermute s m ∘ rear

theorem encode_reverse (J : N → D → K) (a : N → D → F)
    (s : Equiv.Perm N) (m : N → F) :
    Transposes (encode J a s m) (reversePass J a s m) :=
  (((expand_scatter J a).chain front_rear).chain (permute_unpermute s m)).chain front_rear

end Accumulation

section Sampling
variable [Fintype N] [DecidableEq N] [Fintype Q]

def select (ids : Q → N) (y : N → F) (q : Q) : F := y (ids q)

def bucket (ids : Q → N) (w : Q → F) (i : N) : F :=
  ∑ q, if ids q = i then w q else 0

theorem select_bucket (ids : Q → N) :
    Transposes (select (F := F) ids) (bucket ids) := by
  intro w x
  simp only [dot, bucket, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  simp [select, ite_mul]

end Sampling
section Taylor
variable [Fintype K]

/-- The two low coefficients for the double root at one, followed by x. -/
def taylor (idx : K → F) (x : K → F) : Option (Option K) → F
  | none => ∑ k, (idx k + 1) * x k
  | some none => ∑ k, -(idx k + 2) * x k
  | some (some k) => x k

/-- The arithmetic progression added after scattering the padded coordinates. -/
def taylorBack (idx : K → F) (v : Option (Option K) → F) (k : K) : F :=
  v (some (some k)) + (v none - 2 * v (some none)) + idx k * (v none - v (some none))

theorem taylor_transpose (idx : K → F) :
    Transposes (taylor idx) (taylorBack idx) := by
  intro w x
  simp only [dot, Fintype.sum_option, taylor, taylorBack, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro k _
  ring

end Taylor

/-- A sampled forward pass and the reverse pass with two weighted suffix
sums produce exactly the same pairing, including for repeated addresses. -/
theorem sampled_head [Fintype K] [Fintype M] [DecidableEq M] [Fintype N]
    [LinearOrder N] [Fintype D] [Fintype Q]
    {pre : (K → F) → M → F} {post : (M → F) → K → F}
    (hp : Transposes pre post) (J : N → D → M) (a : N → D → F)
    (s : Equiv.Perm N) (m : N → F) (ids : Q → N) :
    Transposes (select ids ∘ encode J a s m ∘ pre)
      (post ∘ reversePass J a s m ∘ bucket ids) :=
  (hp.chain (encode_reverse J a s m)).chain (select_bucket ids)

end ColumnSwitch
