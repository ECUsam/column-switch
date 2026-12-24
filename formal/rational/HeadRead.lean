import MotherProjection
import HeadRatio

/-!
Apply the two-anchor and exact-support results for a fixed partial head
at one address. The list bound is the external input. Both draws are
uniform products with any unused residual coins. The continuation maps
record deterministic implications from a protocol fault to the indicated
geometric event. The bounds on these events are proved from the code.
-/
open Finset CST2 CST2.Tensor CST2.Lift CST2.Coordinates CST2.Bind
open CST2.MotherTable CST2.MotherAnchor
open scoped Classical
noncomputable section
namespace RationalSwitch.Compose.Head

variable {I O C X M Y : Type} [DecidableEq I] [Fintype Y]

inductive Evidence (k l c : Bool) (r : Y → Trace I O C X M) (h : Y → History I)
    (i : I) : Prop
  | anchors {F K N Z : Type} [Field F] [Field K] [Algebra F K]
      [Fintype F] [Fintype K] [Fintype N] [Fintype Z]
      (one : fixed r i .anchor) (reached : ∀ y, i ∈ (h y).keys)
      (D : N → Word Bool 14 → F) (U : N → Word Bool 5 → F)
      (lists : ListBound F D (T l) (L l)) (length : Fintype.card N ≤ n l)
      (base : Fintype.card F = q k) (tower : Fintype.card K = Fintype.card F ^ 3)
      (uniform : Y ≃ Pair K 5 14 × Z)
      (map : ∀ y, (r y).fault i → ¬ Valid K D U (T l) m (uniform y).1)
  | project {F K N Z : Type} [Field F] [Field K] [Algebra F K]
      [Fintype F] [Fintype K] [Fintype N] [Fintype Z]
      (one : fixed r i .projection) (reached : ∀ y, i ∈ (h y).keys)
      (D : N → Word Bool 14 → F) (U : N → Word Bool 5 → F)
      (lists : ListBound F D (T l) (L l)) (length : Fintype.card N ≤ n l)
      (base : Fintype.card F = q k) (tower : Fintype.card K = Fintype.card F ^ 3)
      (z : Pair K 5 14) (valid : Valid K D U (T l) m z)
      (q₀ : Claim F K 5 14) (batch : Fin 4 → Claim F K 5 14)
      (u v : Word Bool 5 → K)
      (first : batch 2 = query F (chi 14 z.1.2) u)
      (second : batch 3 = query F (chi 14 z.2.2) v)
      (uniform : Y ≃ ((Word Bool 5 → K) × (Fin 4 → K)) × Z)
      (map : ∀ y, (r y).fault i → (uniform y).1 ∈ sampleFailures D U (T l) q₀ batch)

variable {k l c : Bool} {r : Y → Trace I O C X M} {h : Y → History I} {i : I}

set_option maxHeartbeats 2000000 in
theorem Evidence.law (e : Evidence k l c r h i) : ReadLaw k l c r h i := by
  obtain ⟨hn, hl, hgap⟩ := params k l
  cases e with
  | @anchors F K N Z _ _ _ _ _ _ _ one reached D U lists length base tower uniform map =>
    apply ordinary false one reached uniform (univ.filter fun z => ¬ Valid K D U (T l) m z)
      (fun y hy => mem_filter.mpr ⟨mem_univ _, map y hy⟩)
    rw [← base] at hl hgap
    have bound := two_anchors (m := m) K lists hl length hgap hn U
    dsimp only at bound
    rw [tower, base] at bound
    simp only [divis, numer, Bool.false_eq_true, ite_false, mul_assoc] at bound ⊢
    exact bound
  | @project F K N Z _ _ _ _ _ _ _ one reached D U lists length base tower z valid
      q₀ batch u v first second uniform map =>
    apply ordinary true one reached uniform (sampleFailures D U (T l) q₀ batch) map
    rw [← base] at hl hgap
    have bound := MotherProjection.projection lists hl length hgap tower valid
      q₀ batch 2 3 first second
    dsimp only at bound
    rw [tower, base] at bound
    simp only [divis, numer, ite_true, mul_assoc, Fintype.card_prod, Fintype.card_fun] at bound ⊢
    exact bound

end RationalSwitch.Compose.Head
