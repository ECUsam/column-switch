import PaperTransfer
import GoodUnique

/-! Compare every normalized solution of the paper's elimination step
with the typed readout. The projected value, entire head support and
contractions are checked by the Option-valued head extractor. -/
noncomputable section
open Finset Polynomial ColumnSwitch
open scoped Classical
namespace RationalSwitch.Paper
open Compose Wire
set_option maxHeartbeats 4000000
set_option maxRecDepth 8400
set_option exponentiation.threshold 2048

variable {B F K I O C : Type} [Field B] [Field F] [Field K] {k l c : Bool}
  [Algebra B K] [Algebra F K] [Fintype F] [Fintype K]
  (d : HeadCode F K k l) (e : Layout K)

def quotientVector (s : Solution B c) (j : Rows (Fin 32) 9) : K :=
  ∑ u : Fin 32, ∑ i : Fin 96, if j.1 = bucket e i u then
    e.basis i * ((s.P i /ₘ s.D).map (algebraMap B K)).coeff (j.2.val * 32 + u.val)
    else 0

omit [Fintype K] in
theorem allSolutions (f : First B c) (large : 1024 + 3 * Numeric.degree c ≤ f.S.card)
    (h : f.rational) (s : Solution B c) (hs : f.solves s) :
    quotientVector e s = input e f := by
  have same (i : Fin 96) : s.P i /ₘ s.D = f.solve.P i /ₘ f.solve.D :=
    Good.quotient_unique f.page.distinct (by omega) s.monic f.solve.monic s.den f.solve.den
      (s.num i) (f.solve.num i) (hs i) (f.exact h i)
  funext j
  unfold quotientVector input
  simp_rw [same, map_divByMonic (algebraMap B K) f.solve.monic]

def offline (a : Sheet B F K l c) : Prop :=
  1024 + 3 * Numeric.degree c ≤ a.first.S.card ∧
  (∃ s, a.first.solves s) ∧
  ∀ s, a.first.solves s →
    let x : Candidate F K := vec (quotientVector e s ∘ e.order.symm)
    x = reader e a ∧
    CST2.HeadExtract.run (sub d a.page) a.page.cols (Head.T l) a.sample.1 x =
      some (parentMatrix d e a) ∧ contract d a.form (parentMatrix d e a)

theorem deterministic (b : Book B F K I O C l c) (stop : I → Prop) (o : O)
    (h : Ready (trace d e b stop) o) : offline d e (b.opening o) := by
  have le := h.1.trans (card_le_card (second e (b.opening o)).subset)
  change 1024 + 3 * Numeric.degree c ≤ ((b.opening o).first.S.image Fin.val).card at le
  rw [card_image_of_injective _ Fin.val_injective] at le
  have rep : (b.opening o).first.rational := h.2.1
  refine ⟨le,(b.opening o).first.exists_solution rep,?_⟩
  intro s hs
  rw [allSolutions e _ le rep s hs]
  exact ⟨rfl,h.2.2.2.2.2⟩

end RationalSwitch.Paper
