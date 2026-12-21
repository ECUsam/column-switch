import HeadExtract
import Packing

/-!
Appendix B.1. Recovering the raw public value from the extracted head.
The low bit belongs to the pair of adjacent packed rows. Its position
is fixed independently of the two public evaluation vectors. Neither
the point nor the evaluation weights are assumed fixed by Frobenius.
-/
open Finset
open scoped Classical
noncomputable section
namespace CST2.HeadValue
open Tensor Lift Coordinates RecordGeometry CST2.Bind Head Packing
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500

variable {K F C N U V : Type} [Field K] [Field F] [Algebra F K] {a b : ℕ}

/-- Append the bit used to distinguish two adjacent rows. -/
def suffix (s : K) : (n : ℕ) → Word K n → Word K (n+1)
  | 0, _ => (s, ())
  | n+1, t => (t.1, suffix s n t.2)

/-- Interleave two vectors by placing the parity bit last. -/
def merge : (n : ℕ) → (Word Bool n → V) → (Word Bool n → V) → Word Bool (n+1) → V
  | 0, u, v, i => if i.1 then v () else u ()
  | n+1, u, v, i => merge n (fun j => u (i.1,j)) (fun j => v (i.1,j)) i.2

theorem merge_map (f : V → U) (n : ℕ) (u v : Word Bool n → V) :
    (fun i => f (merge n u v i)) = merge n (fun j => f (u j)) (fun j => f (v j)) := by
  induction n with
  | zero =>
    funext i
    simp only [merge]
    split <;> rfl
  | succ n ih =>
    funext i
    exact congrFun (ih (fun j => u (i.1,j)) (fun j => v (i.1,j))) i.2

theorem value_merge (n : ℕ) (u v : Word Bool n → K) (s : K) (t : Word K n) :
    value (n+1) (merge n u v) (suffix s n t) =
      (1-s) * value n u t + s * value n v t := by
  induction n with
  | zero =>
    rcases t with ⟨⟩
    refine (value_step 0 (merge 0 u v) s ()).trans ?_
    have he : (fun i : Word Bool 0 => merge 0 u v (false,i)) = u := by
      funext i
      cases i
      rfl
    have ho : (fun i : Word Bool 0 => merge 0 u v (true,i)) = v := by
      funext i
      cases i
      rfl
    rw [he, ho, add_comm]
  | succ n ih =>
    rcases t with ⟨r,t⟩
    change value (n+2) (merge (n+1) u v) (r, suffix s n t) = _
    rw [value_step, value_step n u, value_step n v]
    change r * value (n+1) (merge n (fun j => u (true,j)) (fun j => v (true,j)))
        (suffix s n t) +
      (1-r) * value (n+1) (merge n (fun j => u (false,j)) (fun j => v (false,j)))
        (suffix s n t) = _
    rw [ih, ih]
    ring

theorem parent_merge (u v : Word Bool a → Word Bool b → K)
    (s : K) (t : Word K a) (r : Word K b) :
    parent (a+1) b (merge a u v) (suffix s a t, r) =
      (1-s) * parent a b u (t,r) + s * parent a b v (t,r) := by
  unfold parent
  dsimp only
  rw [merge_map (fun x => value b x r), value_merge]

variable {q₀ : Claim F K a b} {q : C → Claim F K a b}
  {t : Word K a} {r : Word K b} {claimed : K}
  {A A₀ A₁ : Word Bool a → K}

/-- Public evaluation for the uncompressed matrix. -/
theorem native_read (hq : q₀ = query F (chi b r) A)
    (hy : value a A t = claimed) (X : MatrixMap F a b) (hm : Matches q₀ q X) :
    Anchor.key (t,r) (embed K X) = claimed := by
  have h := hm.1
  rw [hq, query_value] at h
  rw [key_eval (t,r) X A]
  change (∑ i, chi a t i * (query F (chi b r) A).eval X i) = _
  rw [h]
  exact hy

/-- The two trace-dual coordinates, evaluated in the challenge field. -/
def dual₀ (φ : K ≃+* K) (ξ : K) : K := φ ξ / (φ ξ - ξ)
def dual₁ (φ : K ≃+* K) (ξ : K) : K := 1 / (ξ - φ ξ)
def read (φ : K ≃+* K) (e : K) (a b : K) : K := e * a + φ (e * b)
def digit (φ : K ≃+* K) (e : K) (x : K) : K := read φ e x x

theorem digit_fixed (φ : K ≃+* K) (e x : K) (he : φ (φ e) = e) (hx : φ (φ x) = x) :
    φ (digit φ e x) = digit φ e x := by
  simp only [digit, read, map_add, map_mul, he, hx]
  exact add_comm ..

/-- The extracted packed symbol itself canonically determines two raw
symbols fixed by the base-field automorphism, even for malicious tables. -/
theorem split_symbol (φ : K ≃+* K) (ξ x : K) (hne : φ ξ ≠ ξ)
    (hz : φ (φ ξ) = ξ) (hx : φ (φ x) = x) :
    let u := digit φ (dual₀ φ ξ) x
    let v := digit φ (dual₁ φ ξ) x
    φ u = u ∧ φ v = v ∧ u + ξ * v = x := by
  dsimp only
  refine ⟨digit_fixed φ _ _ ?_ hx, digit_fixed φ _ _ ?_ hx, ?_⟩
  · simp only [dual₀, map_div₀, map_sub, hz]
  · simp only [dual₁, map_div₀, map_sub, map_one, hz]
  · have h₁ := sub_ne_zero.mpr hne
    have h₂ := sub_ne_zero.mpr (Ne.symm hne)
    simp only [digit, read, dual₀, dual₁, map_mul, map_div₀, map_sub, map_one, hz]
    field_simp
    ring

/-- In the forward direction these coordinates recover the original pair. -/
theorem digits_pack (φ : K ≃+* K) (ξ u v : K) (hne : φ ξ ≠ ξ)
    (hz : φ (φ ξ) = ξ) (hu : φ u = u) (hv : φ v = v) :
    digit φ (dual₀ φ ξ) (u + ξ*v) = u ∧ digit φ (dual₁ φ ξ) (u + ξ*v) = v := by
  have he := unpack_rows φ ξ hne hz (fun _ : Unit => u) (fun _ => v)
    (fun _ => 1) (fun _ => hu) (fun _ => hv)
  simpa only [digit, read, dual₀, dual₁, evalRow, Function.comp_apply, map_one,
    mul_one, Fintype.sum_unique] using he

def row (φ : K ≃+* K) (e : K) (X : MatrixMap F a b)
    (i : Word Bool a) (j : Word Bool b) : K :=
  digit φ e (embed K X j i)

def raw (φ : K ≃+* K) (ξ : K) (X : MatrixMap F a b) :
    Word Bool (a+1) → Word Bool b → K :=
  merge a (row φ (dual₀ φ ξ) X) (row φ (dual₁ φ ξ) X)

theorem raw_pack (φ : K ≃+* K) (ξ : K) (hne : φ ξ ≠ ξ) (hz : φ (φ ξ) = ξ)
    (u v : Word Bool a → Word Bool b → K)
    (hu : ∀ i j, φ (u i j) = u i j) (hv : ∀ i j, φ (v i j) = v i j)
    (X : MatrixMap F a b) (hX : ∀ i j, embed K X j i = u i j + ξ * v i j) :
    raw φ ξ X = merge a u v := by
  unfold raw
  refine congrArg₂ (merge a) ?_ ?_
  · funext i j
    rw [row, hX]
    exact (digits_pack φ ξ _ _ hne hz (hu i j) (hv i j)).1
  · funext i j
    rw [row, hX]
    exact (digits_pack φ ξ _ _ hne hz (hu i j) (hv i j)).2

theorem eval_row (X : MatrixMap F a b) (i : Word Bool a)
    (f : Word Bool b → K) (A : Word Bool a → K) (h : (query F f A).eval X = A) :
    evalRow (fun j => embed K X j i) f = A i := by
  have hi := congrFun h i
  rw [query_eval_apply] at hi
  unfold evalRow
  refine Eq.trans ?_ hi
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem row_value (φ : K ≃+* K) (e : K) (X : MatrixMap F a b)
    (h₀ : (query F (chi b r) A₀).eval X = A₀)
    (h₁ : (query F (φ.symm ∘ chi b r) A₁).eval X = A₁) (i : Word Bool a) :
    value b (row φ e X i) r = read φ e (A₀ i) (A₁ i) := by
  unfold read
  rw [← eval_row X i _ _ h₀, ← eval_row X i _ _ h₁, unpack_eval]
  unfold value evalRow
  exact sum_congr rfl fun _ _ => mul_comm _ _

def answer (φ : K ≃+* K) (ξ s : K) (t : Word K a) (A₀ A₁ : Word Bool a → K) : K :=
  (1-s) * value a (fun i => read φ (dual₀ φ ξ) (A₀ i) (A₁ i)) t +
    s * value a (fun i => read φ (dual₁ φ ξ) (A₀ i) (A₁ i)) t

/-- The scalar reconstructed from the two declared evaluations is the
multilinear evaluation on the raw rows, with the low bit last. -/
theorem packed_read (φ : K ≃+* K) (ξ s : K) (i₀ i₁ : C)
    (hq₀ : q i₀ = query F (chi b r) A₀)
    (hq₁ : q i₁ = query F (φ.symm ∘ chi b r) A₁)
    (hy : answer φ ξ s t A₀ A₁ = claimed)
    (X : MatrixMap F a b) (hm : Matches q₀ q X) :
    parent (a+1) b (raw φ ξ X) (suffix s a t,r) = claimed := by
  have h₀ := hm.2 i₀
  have h₁ := hm.2 i₁
  rw [hq₀, query_value] at h₀
  rw [hq₁, query_value] at h₁
  rw [raw, parent_merge, ← hy]
  unfold answer parent
  dsimp only
  simp only [row_value φ _ X h₀ h₁]

variable [Fintype F] [Fintype K] [Fintype C] [Fintype N]
  {T L m : ℕ} {D : N → Word Bool b → F} {Y : N → Word Bool a → F}
  {z : Word K a × Word K b} {v : K} {val : Word Bool a → K} {w : Draw K C a}
open HeadExtract

/-- B.1 for a native opening, including the actual public value. -/
theorem native (hL : ListBound F D T L) (hq : L < Fintype.card F)
    (hz : Valid K D Y T m z) (star : C) (ha : q star = query F (chi b z.2) val)
    (hv : ∑ i, chi a z.1 i * val i = v)
    (ok : w ∉ sampleFailures D Y T q₀ q)
    (hr : q₀ = query F (chi b r) A) (hy : value a A t = claimed)
    (x : (Word Bool b → F) →ₗ[F] K)
    (ht : T ≤ (supp D (observer F K (Word Bool a) w.1 ∘ Y) x).card)
    (hp : Passed q₀ q (obs w) w.2 x) :
    ∃ X, HeadExtract.run D Y T w.1 x = some X ∧ W D Y T z v X ∧
      (∀ X', W D Y T z v X' → X' = X) ∧ Anchor.key (t,r) (embed K X) = claimed :=
  solved hL hq hz star ha hv ok (fun X => Anchor.key (t,r) (embed K X)) claimed
    (native_read hr hy) x ht hp

/-- B.1 for adjacent packed rows. The final conjunct identifies the
canonical two raw coordinates as fixed symbols over the base subfield. -/
theorem packed (hL : ListBound F D T L) (hq : L < Fintype.card F)
    (hz : Valid K D Y T m z) (star : C) (ha : q star = query F (chi b z.2) val)
    (hv : ∑ i, chi a z.1 i * val i = v)
    (ok : w ∉ sampleFailures D Y T q₀ q)
    (φ : K ≃+* K) (ξ s : K) (hne : φ ξ ≠ ξ) (hξ : φ (φ ξ) = ξ)
    (hbase : ∀ u : F, φ (φ (algebraMap F K u)) = algebraMap F K u)
    (i₀ i₁ : C)
    (hq₀ : q i₀ = query F (chi b r) A₀)
    (hq₁ : q i₁ = query F (φ.symm ∘ chi b r) A₁)
    (hy : answer φ ξ s t A₀ A₁ = claimed)
    (x : (Word Bool b → F) →ₗ[F] K)
    (ht : T ≤ (supp D (observer F K (Word Bool a) w.1 ∘ Y) x).card)
    (hp : Passed q₀ q (obs w) w.2 x) :
    ∃ X, HeadExtract.run D Y T w.1 x = some X ∧ W D Y T z v X ∧
      (∀ X', W D Y T z v X' → X' = X) ∧
      parent (a+1) b (raw φ ξ X) (suffix s a t,r) = claimed ∧
      ∀ i j, let u := row φ (dual₀ φ ξ) X i j
             let v' := row φ (dual₁ φ ξ) X i j
             φ u = u ∧ φ v' = v' ∧ u + ξ * v' = embed K X j i := by
  obtain ⟨X, hx, hw, hu, he⟩ := solved hL hq hz star ha hv ok
    (fun M => parent (a+1) b (raw φ ξ M) (suffix s a t,r)) claimed
    (packed_read φ ξ s i₀ i₁ hq₀ hq₁ hy) x ht hp
  refine ⟨X, hx, hw, hu, he, ?_⟩
  intro i j
  exact split_symbol φ ξ (embed K X j i) hne hξ (hbase _)

end CST2.HeadValue
#print axioms CST2.HeadValue.merge_map
#print axioms CST2.HeadValue.value_merge
#print axioms CST2.HeadValue.parent_merge
#print axioms CST2.HeadValue.native_read
#print axioms CST2.HeadValue.digit_fixed
#print axioms CST2.HeadValue.split_symbol
#print axioms CST2.HeadValue.digits_pack
#print axioms CST2.HeadValue.raw_pack
#print axioms CST2.HeadValue.eval_row
#print axioms CST2.HeadValue.row_value
#print axioms CST2.HeadValue.packed_read
#print axioms CST2.HeadValue.native
#print axioms CST2.HeadValue.packed
