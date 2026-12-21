import ReplyModel
import SingleReply

/-! Appendix A.3 for actual replies and actual supports. The seed event
uses distinct challenges. Its complement gives a uniform, per-reply bound
for the next independent challenge. -/
open Polynomial Finset
open scoped Classical
noncomputable section
namespace CST2.ReplyEvent
open ReplyModel SingleReply ActualPoints
set_option maxHeartbeats 1400000

variable {E V U I : Type} [Field E] [AddCommGroup V] [Module E V]
  [AddCommGroup U] [Module E U] [Fintype E] [Fintype I] [Fintype V]
  {Z T L R m N : ℕ} {S : ℕ → ℕ}
  {D : I → V →ₗ[E] U} {F₀ F₁ : I → U} {present : Finset I}

def bad (D : I → V →ₗ[E] U) (F₀ F₁ : I → U) (present : Finset I) (T : ℕ)
    (first : Bool) (G : (Fin m → E) →ₗ[E] Pair E V)
    (a₀ : Pack E V) (A : (Fin R → E) →ₗ[E] Pack E V) (N : ℕ) : Finset (Fin R → E) :=
  univ.filter fun z =>
    let a := a₀ + A z
    let h := G (Eliminate.H m z)
    ∃ q : E[X], legal first a q ∧ N ≤ (Restore.ex D F₀ F₁ present T
      (left first a h) (right first a h) (c₀ first h) (c₁ first h) q).card

variable {first : Bool} {G : (Fin m → E) →ₗ[E] Pair E V}
  {a₀ : Pack E V} {A : (Fin R → E) →ₗ[E] Pack E V} {z : Fin R → E}

theorem mem_bad : z ∈ bad D F₀ F₁ present T first G a₀ A N ↔
    let a := a₀ + A z
    let h := G (Eliminate.H m z)
    ∃ q : E[X], legal first a q ∧ N ≤ (Restore.ex D F₀ F₁ present T
      (left first a h) (right first a h) (c₀ first h) (c₁ first h) q).card := by
  simp only [bad, mem_filter, mem_univ, true_and]

theorem include_event :
    let r := fun x : points D F₀ F₁ present T => x.val.1
    let y := fun x : points D F₀ F₁ present T => x.val.2
    bad D F₀ F₁ present T first G a₀ A N ⊆
      Witness.event r (Fit.fits first r y G ((obs first r y).comp A)
        (-(obs first r y a₀))) N := by
  intro r y z hz
  obtain ⟨q,hq,hall⟩ := mem_bad.mp hz
  obtain ⟨g,hg⟩ := common first r y G a₀ A z q hq
  refine Witness.mem_event.mpr ⟨g,hall.trans (card_le_card ?_)⟩
  intro t ht
  obtain ⟨v,hp,hfit⟩ := Restore.mem_ex.mp ht
  let x : points D F₀ F₁ present T := ⟨(t,v),hp⟩
  exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hg x (off x).1 (off x).2 hfit⟩,rfl⟩

theorem slice [FiniteDimensional E V] (strong first : Bool) (F₀ F₁ : I → U)
    (hZT : Z < T) (hT : T ≤ Fintype.card I) (hdist : RankFilter.Dist D Z)
    (hl : ListBound D present T L) (dir : Eliminate.Direction E m R)
    (hs : Witness.Schedule S (R + free first))
    (G : (Fin m → E) →ₗ[E] Pair E V) (hd : Function.Surjective G)
    (a₀ : Pack E V) (A : (Fin R → E) →ₗ[E] Pack E V) :
    ((bad D F₀ F₁ present T first G a₀ A (S (R+free first))).card : ℚ) ≤
      p strong first (Fintype.card E) (Fintype.card I) Z T L m R S *
        Fintype.card (Fin R → E) := by
  exact le_trans (Nat.cast_le.mpr (card_le_card include_event))
    (normalized strong first (data F₀ F₁ hZT hT hdist hl) dir hs G hd _ _)

/-- The polynomial is quantified after the seed and before the fresh draw.
Here L bounds the list of whole parent pairs. -/
theorem charge (hok : z ∉ bad D F₀ F₁ present T first G a₀ A N)
    (hl : ListBound (fun i => (D i).prodMap (D i)) present T L)
    (q : E[X]) (hq : legal first (a₀ + A z) q) :
    let a := a₀ + A z
    let h := G (Eliminate.H m z)
    ((Restore.accident D F₀ F₁ present T (left first a h) (right first a h)
        (c₀ first h) (c₁ first h) q).card : ℚ) / Fintype.card E ≤
      ((N:ℚ) + 2 + L * (if first then 4 else 2)) / Fintype.card E := by
  let a := a₀ + A z
  let h := G (Eliminate.H m z)
  have hX : (Restore.ex D F₀ F₁ present T (left first a h) (right first a h)
      (c₀ first h) (c₁ first h) q).card < N := by
    exact lt_of_not_ge fun hge => hok (mem_bad.mpr ⟨q,hq,hge⟩)
  have hL := Restore.parents_card F₀ F₁ hl
  cases first
  · exact Restore.later_charge hX hL hq
  · change q.natDegree ≤ 4 ∧ _ at hq
    exact Restore.first_charge hX hL hq.1

end CST2.ReplyEvent
#print axioms CST2.ReplyEvent.mem_bad
#print axioms CST2.ReplyEvent.include_event
#print axioms CST2.ReplyEvent.slice
#print axioms CST2.ReplyEvent.charge
