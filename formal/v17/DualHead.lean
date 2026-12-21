import FinishHead
import MotherProjection

/-! Deterministic reader for the packed two-anchor head. The four
declarations are built in their transmitted order. No declaration gets
a fixed coefficient. The interpolation check runs on the full observed
agreement set. A candidate must pass both scalar checks and match all
four declarations. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.DualHead
open Tensor Coordinates RecordGeometry CST2.Bind
set_option maxHeartbeats 3200000
set_option maxRecDepth 8500

/-- Everything shared by all openings at a single frozen registration. -/
structure Root (F K N : Type) [Field F] [Field K] [Algebra F K] (a b : ℕ) where
  D : N → Word Bool b → F
  Y : N → Word Bool a → F
  T : ℕ
  z : MotherAnchor.Pair K a b
  key : K × K
  φ : K ≃+* K
  ξ : K
  hne : φ ξ ≠ ξ
  hξ : φ (φ ξ) = ξ
  hbase : ∀ v : F, φ (φ (algebraMap F K v)) = algebraMap F K v

variable {F K N : Type} [Field F] [Field K] [Algebra F K] {a b n L m : ℕ}

structure Opening (r : Root F K N a b) where
  t : Word K a
  s : K
  u : Word K b
  A : Fin 4 → Word Bool a → K
  w : Head.Draw K (Fin 4) a
  answer : K

variable {r : Root F K N a b}

/-- There is no fifth declaration hidden in the projected state. -/
def Opening.q₀ (_o : Opening r) : Claim F K a b :=
  Lift.emptyQuery (chart F K (Word Bool a)) (Word Bool b → F)

def Opening.q (o : Opening r) (i : Fin 4) : Claim F K a b :=
  let d := if i = 0 then chi b o.u else
           if i = 1 then r.φ.symm ∘ chi b o.u else
           if i = 2 then chi b r.z.1.2 else chi b r.z.2.2
  query F d (o.A i)

def Opening.read (o : Opening r) (X : MatrixMap F a b) : K :=
  parent (a+1) b (HeadValue.raw r.φ r.ξ X) (HeadValue.suffix o.s a o.t, o.u)

def Opening.accept (o : Opening r) : Prop :=
  (∑ i, chi a r.z.1.1 i * o.A 2 i) = r.key.1 ∧
  (∑ i, chi a r.z.2.1 i * o.A 3 i) = r.key.2 ∧
  HeadValue.answer r.φ r.ξ o.s o.t (o.A 0) (o.A 1) = o.answer

theorem Opening.checked (o : Opening r) (ha : o.accept) :
    MotherProjection.Checked r.z r.key o.q :=
  ⟨2,3,o.A 2,o.A 3,rfl,rfl,ha.1,ha.2.1⟩

theorem Opening.unpack (o : Opening r) (ha : o.accept) (X : MatrixMap F a b)
    (h : Lift.Matches o.q₀ o.q X) : o.read X = o.answer :=
  HeadValue.packed_read (r := o.u) (t := o.t) (A₀ := o.A 0) (A₁ := o.A 1)
    r.φ r.ξ o.s 0 1 rfl rfl ha.2.2 X h

variable [Fintype N]

def Root.W (c : Root F K N a b) (X : MatrixMap F a b) : Prop :=
  c.T ≤ (supp c.D c.Y X).card ∧ MotherAnchor.keys c.z (embed K X) = c.key

def Opening.state (o : Opening r) (addr : N ↪ Fin n) :=
  FinishHead.state r.D r.Y o.q₀ o.q o.w addr

/-- Reject on failed interpolation, an incorrect declaration, a mismatched
scalar pair or an incorrect public evaluation. -/
def Opening.run (o : Opening r) (x : FinishHead.Candidate F K b) :
    Option (MatrixMap F a b) :=
  (HeadExtract.run r.D r.Y r.T o.w.1 x).bind fun X =>
    if Lift.Matches o.q₀ o.q X ∧ r.W X ∧ o.read X = o.answer then some X else none

variable [Fintype F] [Fintype K]

def Opening.bad (o : Opening r) (m : ℕ) : Prop :=
  ¬ MotherTable.Valid K r.D r.Y r.T m r.z ∨
    o.w ∈ sampleFailures r.D r.Y r.T o.q₀ o.q

omit [Fintype K] in
theorem Root.unique (c : Root F K N a b)
    (hz : MotherTable.Valid K c.D c.Y c.T m c.z)
    {X X' : MatrixMap F a b} (h : c.W X) (h' : c.W X') : X = X' := by
  have mem : ∀ Z, c.W Z → embed K Z ∈ (parentsAt F c.D c.Y c.T).image (embed K) :=
    fun Z hZ => mem_image.mpr ⟨Z, mem_filter.mpr ⟨mem_maps Z, hZ.1⟩, rfl⟩
  exact embed_injective K (hz.1 (mem X h) (mem X' h') (h.2.trans h'.2.symm))

/-- No property of a candidate is needed beyond the two concrete checks
returned by reversing the first switch. -/
theorem Opening.correct (o : Opening r) (addr : N ↪ Fin n)
    (hL : ListBound F r.D r.T L) (hq : L < Fintype.card F)
    (ha : o.accept) (ok : ¬o.bad m) (x : FinishHead.Candidate F K b)
    (hx : ReverseBatch.valid (o.state addr) r.T x) :
    ReverseChain.correct r.W o.read o.answer (o.run x) := by
  have hz : MotherTable.Valid K r.D r.Y r.T m r.z := of_not_not fun h => ok (.inl h)
  have hw : o.w ∉ sampleFailures r.D r.Y r.T o.q₀ o.q := fun h => ok (.inr h)
  obtain ⟨ht,hp⟩ := (FinishHead.valid_iff r.D r.Y o.q₀ o.q o.w addr x).mp hx
  obtain ⟨X,hX⟩ := Head.lift_all hw x ht hp
  have packed : r.W X := by
    refine ⟨?_, MotherProjection.read_key (o.checked ha) hX.2.2⟩
    rw [hX.1]
    unfold Head.obs
    rw [chart_res]
    exact ht
  have value := o.unpack ha X hX.2.2
  refine ⟨X,?_,packed,fun _ h => r.unique hz h packed,value⟩
  rw [run, HeadExtract.run_witness hL hq ht hX]
  exact ite_eq_left ⟨hX.2.2,packed,value⟩

end CST2.DualHead
