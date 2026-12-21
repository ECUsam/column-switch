import DualHeadLocal
import DualRegister
import TapeFees

/-! The two real head tests as functions of one coordinate. All
declarations are fixed while evaluating the projection test. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.V16Head
open DualRegister DualHeadCount DualHeadHistory TapeFees DualJournal
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

variable {Spec F K : Type} [Field F] [Field K] [Fintype F] [Fintype K]
    [Algebra F K] {p : ℕ} [CharP F p]
    (c : Config Spec F K p) (j : Journal Spec) (u : Commit K)

include c in
omit [Algebra F K] [CharP F p] in
theorem card : Fintype.card K = Fintype.card F ^ 3 := by
  rw [c.extension,c.size,← pow_mul]

omit [Algebra F K] [CharP F p] in
theorem small : Fintype.card (Visible c j u) ≤ 65536 :=
  (Fintype.card_le_of_injective _ (addr c j u).injective).trans_eq (Fintype.card_fin _)

theorem subset_prob {A : Type} [Fintype A] (s : Finset A) :
    ProductAverage.prob (fun a => a ∈ s) = (s.card : ℚ) / Fintype.card A := by
  have he : @Finset.filter A (fun a => a ∈ s) (fun _ => Classical.propDecidable _) univ = s := by
    ext a
    simp
  rw [ProductAverage.prob, he]

def pair : Fee (MotherAnchor.Pair K 5 14) where
  test := fun z => z ∈ anchors K (HybridDKT.matrix F c.prime c.coords (addr c j u))
    (columns c j u)
  amount := HybridLocal.beta p .hybrid
  bound := by
    have h := anchor_bound c.prime c.size (card c) (small c j u)
      (DualHeadArk.limit (F:=F) c.prime c.coords (addr c j u)) (columns c j u)
    rw [subset_prob]
    exact h.trans ((DualHeadLocal.entries c.prime).1.trans
      (DualHeadLocal.entries c.prime).2.2.1)

variable (h : Streams K) (o : Response c j h u)

def project : Fee (Head.Draw K (Fin 4) 5) where
  test := fun x => x ∈ projected (parent c j h u).D (parent c j h u).Y
    (parent c j h u).z o.q₀ o.q
  amount := HybridLocal.beta p .hybrid
  bound := by
    have hb := project_bound c.prime c.size (card c) (small c j u)
      (DualHeadArk.limit (F:=F) c.prime c.coords (addr c j u)) (columns c j u)
      (parent c j h u).z o.q₀ o.q (o.A 2) (o.A 3) rfl rfl
    rw [subset_prob]
    exact hb.trans ((DualHeadLocal.entries c.prime).2.1.trans
      (DualHeadLocal.entries c.prime).2.2.2)

theorem covers (bad : o.bad (2^40)) :
    (pair c j u).test (h.anchor u.root) ∨ (project c j u h o).test o.w := by
  rcases (DualHeadHistory.split _ o).mp bad with ha|hp
  · exact .inl (mem_filter.mpr ⟨mem_univ _,ha⟩)
  · right
    change o.w ∈ projected _ _ _ _ _
    rw [projected]
    split
    · exact hp.2
    · rename_i hn
      exact (hn hp.1).elim

end CST2.V16Head
