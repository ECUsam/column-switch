import V16SwitchSheet
import FreshLedger

/-! From the twelve actual events to ten single-coordinate tests.
A potential crossing can pay before the fold itself. The guard keeps
later tests dormant after a crossing. The two batch tests share a gate. -/
open scoped Classical
noncomputable section
namespace CST2.V16Switch
open DrawLaw BatchLaw DualTurn TapeFees
open WorkNumbers (Stage)
set_option maxHeartbeats 490000
set_option maxRecDepth 12000

attribute [local instance 2100] batchFinite

variable {E Y X : Type} [Field E] [Fintype E] [Fintype X]
    {N n i k m Z p : ℕ} {a : ReverseBatch.State E Y N} {b : Block a n i k m}
    {o d : Stage} (s : Sheet b o d Z)

abbrev Position (u : Fin 5) (read : TurnTape E N i → X) :=
  Read (Fin 34 → E) (BatchDraw E N i) E X u read

def fee (u : Fin 5) {read : TurnTape E N i → X} (pos : Position u read) : Fee X :=
  letI := nonzero s
  switchFee b.directions (b.parents d.T) (parents s) (by decide)
    (b.dataAt d.T) o.T (rates E d) (r₁ s) (r₂ s) (r₃ s) pos b.tape

variable (hp : p = 2013265921 ∨ p = 2130706433) (hq : Fintype.card E = p^6)

include hp hq in
theorem fee_le (u : Fin 5) {read : TurnTape E N i → X} (pos : Position u read) :
    (fee s u pos).amount ≤ price p o u := by
  simp only [fee,switchFee]
  split
  · exact (original (a:=d) s.message s.oldRows s.samples hq u).trans_le (paid s.row hp u)
  unfold price
  split
  · have r := s.row
    cases r <;> rcases hp with rfl|rfl <;> decide +kernel
  · exact (HybridLocal.bounds p .hybrid hp).2.1

include hp hq in
theorem bound (u : Fin 5) {read : TurnTape E N i → X} (pos : Position u read) :
    ProductAverage.prob (fee s u pos).test ≤ price p o u :=
  (fee s u pos).bound.trans (fee_le s hp hq u pos)

def Hit : Prop :=
  ∃ u : Fin 5, ∀ {X : Type} [Fintype X] {read : TurnTape E N i → X}
    (pos : Position u read), (fee s u pos).test (read b.tape)

include hp hq in
theorem cover (ok : b.checked) (bad : PathEvents.hit (b.events o.T d.T)) : Hit s := by
  have ha : FiveKeys.lock b.directions (b.parents d.T) b.tape ∨
      sample (b.dataAt d.T) o.T b.tape ∨ cancel (b.dataAt d.T) b.tape ∨
      folds s 1 b.tape ∨ folds s 2 b.tape ∨ folds s 3 b.tape := by
    obtain ⟨hf,hg,hj⟩ := sync s ok
    rw [hf,hg,hj]
    exact (b.all _ _).mpr bad
  obtain ⟨u,hu⟩ := LiveCharge.five (early s) (FiveKeys.lock b.directions (b.parents d.T))
    (sample (b.dataAt d.T) o.T) (cancel (b.dataAt d.T)) (folds s)
    (prefixes s hp hq) b.tape ha
  exact ⟨u, fun {_} _ {_} _ => ⟨hu.1,b.tape,(hist _ _ _ u).refl' _,rfl,hu.2⟩⟩

/- On every completion with a different value at this one key, the
history and the frozen experiment must match. The remaining draws
may differ. No independence of the accepted transcript is required. -/
include hp hq in
theorem local_fee {J : Type} [DecidableEq J] {W : J → Type} [∀ j, Fintype (W j)]
    (u : Fin 5) {j : J} {read : TurnTape E N i → W j} (pos : Position u read)
    (event : (∀ k, W k) → Prop) (x : ∀ k, W k)
    (ctx : ∀ y, event (Function.update x j y) → ∃ v,
      (hist _ _ _ u).r b.tape v ∧ read v = y ∧
      LiveCharge.enabled (early s) (FiveKeys.lock b.directions (b.parents d.T))
        (sample (b.dataAt d.T) o.T) (cancel (b.dataAt d.T)) (folds s) v u) :
    FreshLedger.paid event (price p o u) j x := by
  refine ⟨fee s u pos,fee_le s hp hq u pos,?_⟩
  intro y hy
  obtain ⟨v,hv,rfl,inside,fail⟩ := ctx y hy
  rw [← Adaptive.adapted _ _ u hv] at inside
  exact ⟨inside,v,hv,rfl,fail⟩

variable {src : ReverseBatch.State E Y 65536} {z : Switches src}
    (h₁ : Sheet z.first (HybridLocal.first .hybrid) HybridLocal.middle 2283)
    (h₂ : Sheet z.second HybridLocal.middle HybridLocal.last 293)

theorem both (hp : p = 2013265921 ∨ p = 2130706433) (hq : Fintype.card E = p^6)
    (ok : z.checked) (bad : PathEvents.hit z.events) : Hit h₁ ∨ Hit h₂ := by
  obtain ⟨e,he,ev⟩ := bad
  rcases List.mem_append.mp he with h|h
  · exact .inl (cover h₁ hp hq ok.1 ⟨e,h,ev⟩)
  · exact .inr (cover h₂ hp hq ok.2 ⟨e,h,ev⟩)

end CST2.V16Switch
#print axioms CST2.V16Switch.fee_le
#print axioms CST2.V16Switch.bound
#print axioms CST2.V16Switch.cover
#print axioms CST2.V16Switch.local_fee
#print axioms CST2.V16Switch.both
