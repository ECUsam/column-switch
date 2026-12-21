import HeadValue
import ReverseChain

/-! Appendix B.1. The head stage checks the registered scalar and reads the
public value using either native or adjacent packed rows. Its input is the
actual projected agreement condition returned by reversing the old batch.
The local failure event excludes neither future transcripts nor competitors.
-/
open Finset
open scoped Classical
noncomputable section
namespace CST2.FinishHead
open Tensor Lift Coordinates RecordGeometry CST2.Bind Head
set_option maxHeartbeats 2800000
set_option maxRecDepth 8000

variable {F K N C : Type} [Field F] [Field K] [Algebra F K] [Fintype N] [Fintype C]
  {a b T n m L : ℕ}

abbrev Candidate (F K : Type) [Field F] [Field K] [Algebra F K] (b : ℕ) :=
  (Word Bool b → F) →ₗ[F] K

def start (D : N → Word Bool b → F) (Y : N → Word Bool a → F)
    (T : ℕ) (q₀ : Claim F K a b) (q : C → Claim F K a b)
    (w : Draw K C a) (x : Candidate F K b) : Prop :=
  T ≤ (supp D (observer F K (Word Bool a) w.1 ∘ Y) x).card ∧
    Passed q₀ q (obs w) w.2 x

section Alignment
variable (D : N → Word Bool b → F) (Y : N → Word Bool a → F)
  (q₀ : Claim F K a b) (q : C → Claim F K a b) (w : Draw K C a) (addr : N ↪ Fin n)

/-- Missing addresses are outside the image of addr. The sign of delta
agrees with the old inner product minus the old assertion. -/
def state : ReverseBatch.State K (Candidate F K b) n where
  present := univ.map addr
  delta x := -(q₀.pass (obs w) x + ∑ i, w.2 i * (q i).pass (obs w) x)
  residual x j := if h : ∃ i, addr i = j then
    x (D h.choose) - observer F K (Word Bool a) w.1 (Y h.choose) else 0

theorem residual (x : Candidate F K b) (i : N) :
    (state D Y q₀ q w addr).residual x (addr i) =
      x (D i) - observer F K (Word Bool a) w.1 (Y i) := by
  have h : ∃ j, addr j = addr i := ⟨i,rfl⟩
  change (if h : ∃ j, addr j = addr i then
    x (D h.choose) - observer F K (Word Bool a) w.1 (Y h.choose) else 0) = _
  rw [dite_eq_left h, addr.injective h.choose_spec]

theorem support (x : Candidate F K b) :
    ReverseBatch.support (state D Y q₀ q w addr) x =
      (supp D (observer F K (Word Bool a) w.1 ∘ Y) x).map addr := by
  ext j
  constructor
  · intro hj
    obtain ⟨hj,hr⟩ := mem_filter.mp hj
    obtain ⟨i,_,rfl⟩ := mem_map.mp hj
    rw [residual,sub_eq_zero] at hr
    exact mem_map.mpr ⟨i,mem_supp.mpr hr,rfl⟩
  · intro hj
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
    refine mem_filter.mpr ⟨mem_map.mpr ⟨i,mem_univ _,rfl⟩,?_⟩
    rw [residual,sub_eq_zero]
    exact mem_supp.mp hi

theorem valid_iff (x : Candidate F K b) :
    ReverseBatch.valid (state D Y q₀ q w addr) T x ↔ start D Y T q₀ q w x := by
  unfold ReverseBatch.valid start
  rw [support, card_map]
  exact and_congr_right fun _ => neg_eq_zero

/-- A tail starting with the projected batch can be passed to either
head reader without supplying a support-translation hypothesis. -/
def connect (p : ReverseChain.Leg (ReverseBatch.valid (state D Y q₀ q w addr) T)
    (fun _ : Unit => True)) : ReverseChain.Leg (start D Y T q₀ q w) (fun _ : Unit => True) where
  run := p.run
  accept := p.accept
  bad := p.bad
  back ha ok y hy := by
    obtain ⟨x,hx,hv⟩ := p.back ha ok y hy
    exact ⟨x,hx,(valid_iff D Y q₀ q w addr x).mp hv⟩
end Alignment

/-- The public observation fixes a point on the raw matrix.
In the packed branch phi is the field automorphism and s the last row bit. -/
inductive View (F K C : Type) [Field F] [Field K] [Algebra F K] (a b : ℕ)
  | native (t : Word K a) (r : Word K b) (A : Word Bool a → K)
  | packed (φ : K ≃+* K) (ξ : K) (hne : φ ξ ≠ ξ) (hξ : φ (φ ξ) = ξ)
      (hbase : ∀ u : F, φ (φ (algebraMap F K u)) = algebraMap F K u)
      (t : Word K a) (s : K) (r : Word K b)
      (i₀ i₁ : C) (A₀ A₁ : Word Bool a → K)

def View.read (d : View F K C a b) (X : MatrixMap F a b) : K :=
  match d with
  | .native t r _ => Anchor.key (t,r) (embed K X)
  | .packed φ ξ _ _ _ t s r _ _ _ _ =>
      parent (a+1) b (HeadValue.raw φ ξ X) (HeadValue.suffix s a t,r)

def View.test (d : View F K C a b) (q₀ : Claim F K a b) (q : C → Claim F K a b)
    (y : K) : Prop :=
  match d with
  | .native t r A => q₀ = query F (chi b r) A ∧ value a A t = y
  | .packed φ ξ _ _ _ t s r i₀ i₁ A₀ A₁ =>
      q i₀ = query F (chi b r) A₀ ∧ q i₁ = query F (φ.symm ∘ chi b r) A₁ ∧
      HeadValue.answer φ ξ s t A₀ A₁ = y

omit [Fintype C] in
theorem View.read_spec (d : View F K C a b)
    {q₀ : Claim F K a b} {q : C → Claim F K a b} {y : K}
    (h : d.test q₀ q y) (X : MatrixMap F a b) (hm : Matches q₀ q X) :
    d.read X = y := by
  cases d with
  | native t r A =>
    exact HeadValue.native_read h.1 h.2 X hm
  | packed φ ξ _ _ _ t s r i₀ i₁ A₀ A₁ =>
    exact HeadValue.packed_read φ ξ s i₀ i₁ h.1 h.2.1 h.2.2 X hm

structure Opening (C : Type) [Fintype C]
    (D : N → Word Bool b → F) (Y : N → Word Bool a → F)
    (T : ℕ) (z : Word K a × Word K b) (v : K) where
  q₀ : Claim F K a b
  q : C → Claim F K a b
  w : Draw K C a
  star : C
  val : Word Bool a → K
  view : View F K C a b
  answer : K
  tail : ReverseChain.Leg (start D Y T q₀ q w) (fun _ : Unit => True)

variable {D : N → Word Bool b → F} {Y : N → Word Bool a → F}
  {z : Word K a × Word K b} {v : K}

def Opening.reader (o : Opening C D Y T z v) : MatrixMap F a b → K := o.view.read

def Opening.accept (o : Opening C D Y T z v) : Prop :=
  o.tail.accept ∧ o.q o.star = query F (chi b z.2) o.val ∧
    (∑ i, chi a z.1 i * o.val i) = v ∧ o.view.test o.q₀ o.q o.answer

def Opening.out (o : Opening C D Y T z v) : Option (MatrixMap F a b) :=
  ReverseChain.execute o.tail (HeadExtract.run D Y T o.w.1)

variable [Fintype F] [Fintype K]

def Opening.bad (o : Opening C D Y T z v) (m : ℕ) : Prop :=
  ¬Valid K D Y T m z ∨ o.w ∈ sampleFailures D Y T o.q₀ o.q ∨ o.tail.bad

/-- Head and tail on a single completed opening. The local failure
predicate does not condition on acceptance or any future choice. -/
theorem Opening.correct (o : Opening C D Y T z v) (hL : ListBound F D T L)
    (hq : L < Fintype.card F) (ha : o.accept) (ok : ¬o.bad m) :
    ReverseChain.correct (HeadExtract.W D Y T z v) o.reader o.answer o.out := by
  have hz : Valid K D Y T m z := of_not_not fun f => ok (.inl f)
  have hw : o.w ∉ sampleFailures D Y T o.q₀ o.q := fun f => ok (.inr (.inl f))
  refine ReverseChain.extract o.tail (HeadExtract.run D Y T o.w.1)
    (HeadExtract.W D Y T z v) o.reader o.answer ?_ ha.1 (fun f => ok (.inr (.inr f)))
  intro x hx
  exact HeadExtract.solved hL hq hz o.star ha.2.1 ha.2.2.1 hw
    o.reader o.answer (o.view.read_spec ha.2.2.2) x hx.1 hx.2

theorem Opening.common {C' : Type} [Fintype C'] (o : Opening C D Y T z v)
    (o' : Opening C' D Y T z v) (hL : ListBound F D T L) (hq : L < Fintype.card F)
    (ha : o.accept) (ok : ¬o.bad m) (ha' : o'.accept) (ok' : ¬o'.bad m) :
    o.out = o'.out ∧ ∃ X, HeadExtract.W D Y T z v X ∧
      o.reader X = o.answer ∧ o'.reader X = o'.answer :=
  ReverseChain.common (o.correct hL hq ha ok) (o'.correct hL hq ha' ok')

end CST2.FinishHead
#print axioms CST2.FinishHead.residual
#print axioms CST2.FinishHead.support
#print axioms CST2.FinishHead.valid_iff
#print axioms CST2.FinishHead.View.read_spec
#print axioms CST2.FinishHead.Opening.correct
#print axioms CST2.FinishHead.Opening.common
