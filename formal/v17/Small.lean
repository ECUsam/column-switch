import Residual
import Chart

/-! The boundary case of Lemma 4.2 when at most one column is available.
Every rank-one record has a nonempty support, irrespective of T. -/
open Finset CST2.Coordinates
open scoped Classical
namespace CST2

theorem small_records {F N I B : Type} [Field F] [Fintype N] [Fintype B]
    (K : Type) [Field K] [Algebra F K] {D : N → I → F} (Y : N → B → F)
    {T n : ℕ} (hN : Fintype.card N ≤ n) (hn : n < 2) :
    (Lift.recordsOne (chart F K B) D Y T).card ≤ n := by
  let S := Lift.recordsOne (chart F K B) D Y T
  have nonempty (s : Finset N) (hs : s ∈ S) : 0 < s.card := by
    have hi : Function.Injective (chartLinear F K B) := (chart F K B).emb.injective
    obtain ⟨j,hj,_⟩ := Residual.obstruction hs (chartLinear F K B) hi 0
    exact card_pos.mpr ⟨j,hj⟩
  by_cases hS : S.Nonempty
  · obtain ⟨s,hs⟩ := hS
    have hpos := (nonempty s hs).trans_le (card_le_univ s)
    have hsub : S ⊆ {univ} := by
      intro t ht
      apply mem_singleton.mpr
      apply eq_univ_of_card
      have hlow := nonempty t ht
      have hupp := card_le_univ t
      omega
    calc
      _ ≤ ({univ} : Finset (Finset N)).card := card_le_card hsub
      _ = 1 := card_singleton _
      _ ≤ n := by omega
  · change S.card ≤ n
    rw [not_nonempty_iff_eq_empty.mp hS,card_empty]
    exact Nat.zero_le _

end CST2

#print axioms CST2.small_records
