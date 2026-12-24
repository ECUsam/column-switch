import MotherTable
import MotherSample
import Corollary43

/-! Paired anchors for the projected opening. Both responses can be chosen
after observing the keys. For an off-line record only one coefficient
is needed, even if both memberships fail. -/
open Finset Module
open scoped Classical
noncomputable section
namespace CST2.MotherProjection
open Tensor Lift Coordinates RecordGeometry CST2.Bind MotherTable MotherAnchor
set_option maxHeartbeats 1300000
variable {F K N C C' : Type} [Field F] [Field K] [Algebra F K]
  [Fintype F] [Fintype N] {a b n m T L : ℕ}
  {D : N → Word Bool b → F} {Y : N → Word Bool a → F}
  {z : Pair K a b}

theorem compatible_filter {R : Type} (s : Finset R) (p q : R → Prop)
    [d : DecidablePred p] [e : DecidablePred q] (h : ∀ r, p r → q r) :
    @Finset.filter R p d s ⊆ @Finset.filter R q e s := by
  intro r hr
  obtain ⟨hr,hp⟩ := mem_filter.mp hr
  exact mem_filter.mpr ⟨hr,h r hp⟩

theorem both (hz : Valid K D Y T m z) (u v : Word Bool a → K) :
    MotherSample.GoodBoth (chart F K (Word Bool a)) D Y T m
      (query F (chi b z.1.2) u) (query F (chi b z.2.2) v) := by
  intro y y'
  have h := (hz.2 (y,y')).le
  refine le_trans (card_le_card (Finset.image_mono _ ?_)) h
  apply compatible_filter
  intro r hr
  simp only [onLine, query_eval, lines, Geometry.line, embed] at hr ⊢
  exact hr

variable [Fintype K] [Fintype C]

theorem projection (hL : ListBound F D T L) (hq : L < Fintype.card F)
    (hN : Fintype.card N ≤ n) (hn : n - T < Fintype.card F)
    (hk : Fintype.card K = Fintype.card F ^ 3)
    (hz : Valid K D Y T m z)
    (q₀ : Claim F K a b) (q : C → Claim F K a b) (i j : C)
    {u v : Word Bool a → K}
    (hi : q i = query F (chi b z.1.2) u) (hj : q j = query F (chi b z.2.2) v) :
    let qf := Fintype.card F
    let c := qf - (n - T)
    let J := (qf * L) / c
    let Q := Fintype.card K
    c*qf^4*Q*(Q*(sampleFailures D Y T q₀ q).card) ≤
      ((2*J+m)*c*qf^4*Q + L*qf*Q^2 + 2*L*qf^6) *
        Fintype.card ((Word Bool a → K) × (C → K)) := by
  apply MotherSample.sample_bound hL hq hN hn hk Y m q₀ q i j
  rw [hi,hj]
  exact both hz u v

/-- The two verified scalar checks use the same seed pair and commitments
in every opening. Responses and ordinary claims can all be different. -/
def Checked (z : Pair K a b) (key : K × K) (q : C → Claim F K a b) : Prop :=
  ∃ i j : C, ∃ u v : Word Bool a → K,
    q i = query F (chi b z.1.2) u ∧ q j = query F (chi b z.2.2) v ∧
    (∑ t, chi a z.1.1 t * u t) = key.1 ∧ (∑ t, chi a z.2.1 t * v t) = key.2

omit [Fintype F] [Fintype N] [Fintype K] [Fintype C] in
theorem read_key {q₀ : Claim F K a b} {q : C → Claim F K a b} {key : K × K}
    {X : MatrixMap F a b} (h : Checked z key q) (hx : Matches q₀ q X) :
    keys z (embed K X) = key := by
  obtain ⟨i,j,u,v,hi,hj,hu,hv⟩ := h
  have g := hx.2 i
  have g' := hx.2 j
  rw [hi, query_value] at g
  rw [hj, query_value] at g'
  unfold keys
  rw [key_eval z.1 X u, key_eval z.2 X v, g, g', hu, hv]

theorem unique_openings [Fintype C']
    {q₀ q₀' : Claim F K a b} {q : C → Claim F K a b} {q' : C' → Claim F K a b}
    {key : K × K} {w : Head.Draw K C a} {w' : Head.Draw K C' a}
    {x x' : (Word Bool b → F) →ₗ[F] K}
    (hz : Valid K D Y T m z) (h : Checked z key q) (h' : Checked z key q')
    (ht : T ≤ (supp D (observer F K (Word Bool a) w.1 ∘ Y) x).card)
    (ht' : T ≤ (supp D (observer F K (Word Bool a) w'.1 ∘ Y) x').card)
    (hp : Passed q₀ q (Head.obs w) w.2 x) (hp' : Passed q₀' q' (Head.obs w') w'.2 x')
    (ok : w ∉ sampleFailures D Y T q₀ q)
    (ok' : w' ∉ sampleFailures D Y T q₀' q') :
    ∃! X, Witness D Y q₀ q (Head.obs w) x X ∧ Witness D Y q₀' q' (Head.obs w') x' X := by
  have reg {A : Type} {base : Claim F K a b} {qs : A → Claim F K a b}
      {r : Head.Draw K A a} {msg : (Word Bool b → F) →ₗ[F] K} {X : MatrixMap F a b}
      (hc : Checked z key qs)
      (hs : T ≤ (supp D (observer F K (Word Bool a) r.1 ∘ Y) msg).card)
      (hx : Witness D Y base qs (Head.obs r) msg X) :
      embed K X ∈ (parentsAt F D Y T).image (embed K) ∧ keys z (embed K X) = key := by
    refine ⟨mem_image.mpr ⟨X,mem_filter.mpr ⟨mem_maps X,?_⟩,rfl⟩,read_key hc hx.2.2⟩
    rw [hx.1]
    unfold Head.obs
    rw [chart_res]
    exact hs
  obtain ⟨X,hX⟩ := Head.lift_all ok x ht hp
  obtain ⟨X',hX'⟩ := Head.lift_all ok' x' ht' hp'
  obtain ⟨s,e⟩ := reg h ht hX
  obtain ⟨s',e'⟩ := reg h' ht' hX'
  have eq : X' = X := embed_injective K (hz.1 s' s (e'.trans e.symm))
  subst X'
  refine ⟨X,⟨hX,hX'⟩,?_⟩
  intro Z hZ
  obtain ⟨t,f⟩ := reg h ht hZ.1
  exact embed_injective K (hz.1 t s (f.trans e.symm))

end CST2.MotherProjection
#print axioms CST2.MotherProjection.compatible_filter
#print axioms CST2.MotherProjection.both
#print axioms CST2.MotherProjection.projection
#print axioms CST2.MotherProjection.read_key
#print axioms CST2.MotherProjection.unique_openings
