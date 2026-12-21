import GoldTriple
import GoldMoment
import DenseRows

/-! The final-layer gate score is indexed by output address, so a
gate appears twice. Its two addresses are exchanged by the side
permutation. The uniform upper estimate and the local marking
inequality are separate inputs, both stated before the contradiction. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.GoldList
open GoldGap GoldTriple GoldMoment CodeProject
set_option maxHeartbeats 2000000

variable {F : Type} [Field F] [Fintype F] {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

def marked (side : I ≃ I) (s : Finset (J → F)) (hit : (J → F) → Finset I)
    (p : I → (J → F) → (J → F) → (J → F) → ℚ) :=
  ∀ i, ∃ v : ℚ, let x := fraction s hit i
                 let y := fraction s hit (side i)
                 v ≤ (x+y)/2 ∧ 0 ≤ 1-x-y+v ∧ 0 ≤ v ∧ M^3 * localScore x y v ≤ all3 s (p i)

theorem scalar (A : I → J → F) (hn : Fintype.card I = 262144)
    (hz : ∀ u : J → F, u ≠ 0 → (univ.filter fun i => encode A u i = 0).card ≤ 37785)
    (side : I ≃ I) (p : I → (J → F) → (J → F) → (J → F) → ℚ)
    (upperAll : ∀ x y z, ∑ i, p i x y z ≤ n * price x y z)
    (lowerAll : ∀ (s : Finset (J → F)) (hit : (J → F) → Finset I),
      s.card = 220000 → (∀ x ∈ s, (hit x).card = 99514) →
      (∀ x ∈ s, ∀ y ∈ s, ∀ i, i ∈ hit x → i ∈ hit y → encode A x i = encode A y i) →
      marked side s hit p) :
    scalarList A 99514 220000 := by
  intro y
  by_contra! h
  obtain ⟨s,hs,hc⟩ := exists_subset_card_eq h
  obtain ⟨hit,hh,ht⟩ := CodeJohnson.trim s (hits A (fun _ => True) y)
    (fun x hx => mem_candidates.mp (hs hx))
  have agree (x) (_ : x ∈ s) z (_ : z ∈ s) i (hx : i ∈ hit x) (hz : i ∈ hit z) :
      encode A x i = encode A z i :=
    (mem_hits.mp (hh _ hx)).2.trans (mem_hits.mp (hh _ hz)).2.symm
  have pair : ∀ x ∈ s, ∀ z ∈ s, x ≠ z → (hit x ∩ hit z).card ≤ 37785 := by
    intro x hx z hz' hne
    refine le_trans (card_le_card ?_) (hz (x-z) (sub_ne_zero.mpr hne))
    intro i hi
    obtain ⟨ha,hb⟩ := mem_inter.mp hi
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simp only [encode,Pi.sub_apply,smul_sub,sum_sub_distrib]
    exact sub_eq_zero.mpr (agree _ hx _ hz' _ ha hb)
  have lo := lower s hit hc hn ht pair side (fun i => all3 s (p i)) (lowerAll s hit hc ht agree)
  have hi := upper s hc p (fun x _ z _ w _ => upperAll x z w)
  have hbad := lo.trans hi
  have he : n * (M^3 * high) < M^3 * (n * low V) := by decide +kernel
  exact he.not_ge hbad

end CST2.GoldList
#print axioms CST2.GoldList.scalar
