import PathOpening
import WorkNumbers
import TapeFees

/-! Two distinct nongate tests for the beginning of B.1. The projected
test is charged only on a valid anchor prefix, with a declaration
already fixed. In particular we do not charge their sum to one key. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.HeadFees
open Tensor Coordinates CST2.Bind Head PathOpening ProductAverage TapeFees WorkNumbers
set_option maxHeartbeats 6500000
set_option maxRecDepth 7000

def cut (r : Profile) : ℕ :=
  if r.packed then 7*2^53 else (q r-1)/3

def conditions (qf qk n T L m : ℕ) (r : Profile) : Prop :=
  let c : ℕ := qf - (n-T)
  let j : ℕ := qf*L/c
  let u : ℕ := c^3*(qk*m*(m-1)*(m-n))
  let t : ℕ := 20*(j*(j-1)/2)*m*(m-1)*(m-n)*c^3 + 15*(qf^2*L)^3
  let v : ℕ := c*qf^4*qk*qk
  let p : ℕ := (2*j+m)*c*qf^4*qk + L*qf*qk^2 + 2*L*qf^6
  n-T < qf ∧ n < m ∧ 0 < u ∧ 0 < v ∧ (t:ℚ)/u ≤ anc r ∧ (p:ℚ)/v ≤ proj r ∧
    anc r ≤ beta r ∧ proj r ≤ beta r

instance (qf qk n T L m : ℕ) (r : Profile) : Decidable (conditions qf qk n T L m r) := by
  unfold conditions
  dsimp only
  infer_instance

theorem checked : profiles.all (fun r => decide
    (conditions (q r) (q r^3) r.head.n r.head.T r.head.L (cut r) r)) = true := by
  decide +kernel

theorem ratio {u t N S : ℕ} (hu : 0 < u) (hn : 0 < N) (h : u*S ≤ t*N) :
    (S:ℚ)/N ≤ (t:ℚ)/u := by
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hu)).mpr
  rw [mul_comm _ (u:ℚ)]
  exact_mod_cast h

theorem mass {Z : Type} [Fintype Z] (P : Z → Prop) (S : Finset Z)
    (he : ∀ z, P z ↔ z ∈ S) : prob P = (S.card:ℚ)/Fintype.card Z := by
  have h : univ.filter P = S := by ext z; simp only [mem_filter,mem_univ,true_and,he]
  rw [prob,h]

variable {F K C : Type} [Field F] [Field K] [Algebra F K]
  [Fintype F] [Fintype K] [Fintype C] {a b : ℕ} (o : Transcript F K C a b) (r : Profile)

structure Fits : Prop where
  profile : r ∈ profiles
  field : Fintype.card F = q r
  cubic : Fintype.card K = Fintype.card F ^ 3
  length : o.n = r.head.n
  threshold : o.T = r.head.T
  listCap : o.L = r.head.L
  cutoff : o.m = cut r
  total : a+b ≤ 20
  columns : b ≤ 15

theorem bounds (h : Fits o r) :
    conditions (Fintype.card F) (Fintype.card K) o.n o.T o.L o.m r := by
  rw [h.cubic,h.field,h.length,h.threshold,h.listCap,h.cutoff]
  exact of_decide_eq_true (List.all_eq_true.mp checked r h.profile)

omit [Fintype F] in
theorem visible : Fintype.card (Fin o.visible) ≤ o.n := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective o.addr o.addr.injective

def anchor (h : Fits o r) (hl : setupOK o) : Fee (Word K a × Word K b) where
  test := fun z => ¬ Valid K o.D o.Y o.T o.m z
  amount := anc r
  bound := by
    obtain ⟨hn,hm,hu,_,hanc,_⟩ := bounds o r h
    apply le_trans _ hanc
    rw [mass _ (univ.filter fun z => ¬ Valid K o.D o.Y o.T o.m z) (by intro z; simp)]
    apply ratio hu (Fintype.card_pos_iff.mpr ⟨o.z⟩)
    have h₀ := lemma42 K hl.1 hl.2 (visible o) hn hm o.Y
    dsimp only at h₀
    rw [Nat.choose_two_right] at h₀
    rw [Nat.mul_assoc ((_ - _) ^ 3)]
    refine le_trans h₀ ?_
    have ha := h.total
    have hb := h.columns
    gcongr

def projection (h : Fits o r) (hl : setupOK o) (hz : Valid K o.D o.Y o.T o.m o.z)
    (hq : o.q o.star = query F (chi b o.z.2) o.val) : Fee (Draw K C a) where
  test := fun w => w ∈ sampleFailures o.D o.Y o.T o.q₀ o.q
  amount := proj r
  bound := by
    obtain ⟨hn,_,_,hv,_,hproj,_⟩ := bounds o r h
    apply le_trans _ hproj
    rw [mass _ (sampleFailures o.D o.Y o.T o.q₀ o.q) (fun _ => Iff.rfl)]
    apply ratio hv (Fintype.card_pos_iff.mpr ⟨o.w⟩)
    have h₀ := corollary43 hl.1 hl.2 (visible o) hn h.cubic hz o.q₀ o.q o.star hq
    rw [Nat.mul_assoc ((_ - _)*_^4*_)]
    exact h₀

theorem head (h : Fits o r) (hl : setupOK o) (ha : (opening o).accept) :
    (anchor o r h hl).amount ≤ beta r ∧
    (∀ hz, (projection o r h hl hz ha.2.1).amount ≤ beta r) ∧
    (PathEvents.hit (entries o) ↔
      (anchor o r h hl).test o.z ∨
      (∃ hz, (projection o r h hl hz ha.2.1).test o.w) ∨ PathEvents.hit (PathEvents.events o.tail)) := by
  obtain ⟨_,_,_,_,_,_,h₁,h₂⟩ := bounds o r h
  refine ⟨h₁,fun _ => h₂,?_⟩
  rw [entries, PathEvents.cons, PathEvents.cons]
  by_cases hz : Valid K o.D o.Y o.T o.m o.z
  · simp only [anchor,projection,hz,exists_const]
  · exact iff_of_true (.inl hz) (.inl hz)

end CST2.HeadFees
#print axioms CST2.HeadFees.checked
#print axioms CST2.HeadFees.ratio
#print axioms CST2.HeadFees.mass
#print axioms CST2.HeadFees.bounds
#print axioms CST2.HeadFees.visible
#print axioms CST2.HeadFees.head
