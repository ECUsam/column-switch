import ReplyEvent
import ProfileFit
import AffineBatch

/-! A folded table is fixed by the visible prefix, before the direction
seed is varied. The cap on ordered parent pairs also bounds single rows.
Indices can represent whole leaves with arbitrary vector-valued outputs. -/
open Polynomial Finset
open scoped Classical
noncomputable section
namespace CST2.FoldStage
open ReplyModel ActualPoints SingleReply
set_option maxHeartbeats 1400000

variable {E V U C : Type} [Field E] [AddCommGroup V] [Module E V]
  [AddCommGroup U] [Module E U] [Fintype V]
  {n Z T L m R : ℕ}

theorem diagonal {I : Type} [Fintype I] {D : I → V →ₗ[E] U} {present : Finset I}
    (hl : ListBound (fun i => (D i).prodMap (D i)) present T L) :
    ListBound D present T L := by
  intro F
  refine le_trans ?_ (hl (fun i => (F i,F i)))
  apply card_le_card_of_injOn (fun x => (x,x))
  · intro x hx
    refine mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.trans (card_le_card ?_)⟩
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact ⟨hi.1,Prod.ext hi.2 hi.2⟩
  · exact fun _ _ _ _ h => (Prod.mk.inj h).1

structure Table (E V U C : Type) [Field E] [AddCommGroup V] [Module E V]
    [AddCommGroup U] [Module E U] [Fintype V] (n Z T L R : ℕ) where
  D : Fin n → V →ₗ[E] U
  F₀ : C → Fin n → U
  F₁ : C → Fin n → U
  present : C → Finset (Fin n)
  a₀ : C → Pack E V
  A : C → (Fin R → E) →ₗ[E] Pack E V
  dist : RankFilter.Dist D Z
  lists : ∀ x, ListBound (fun i => (D i).prodMap (D i)) (present x) T L

variable [Fintype E]

def seeds (s : Table E V U C n Z T L R) (first : Bool) (S : ℕ → ℕ)
    (G : C → (Fin m → E) →ₗ[E] Pair E V) (x : C) :=
  ReplyEvent.bad s.D (s.F₀ x) (s.F₁ x) (s.present x) T first (G x)
    (s.a₀ x) (s.A x) (S (R+free first))

theorem mass [FiniteDimensional E V] (s : Table E V U C n Z T L R)
    (strong first : Bool) (S : ℕ → ℕ) (G : C → (Fin m → E) →ₗ[E] Pair E V)
    (hZT : Z < T) (hT : T ≤ n) (dir : Eliminate.Direction E m R)
    (hs : Witness.Schedule S (R + free first)) (x : C) (hd : Function.Surjective (G x)) :
    ((seeds s first S G x).card : ℚ) ≤
      p strong first (Fintype.card E) n Z T L m R S * Fintype.card (Fin R → E) := by
  have ht : T ≤ Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using hT
  simpa only [Fintype.card_fin, seeds] using
    ReplyEvent.slice strong first (s.F₀ x) (s.F₁ x) hZT ht s.dist (diagonal (s.lists x))
      dir hs (G x) hd (s.a₀ x) (s.A x)

theorem fresh (s : Table E V U C n Z T L R) (first : Bool) (S : ℕ → ℕ)
    (G : C → (Fin m → E) →ₗ[E] Pair E V) (x : C) (z : Fin R → E)
    (hok : z ∉ seeds s first S G x) (q : E[X]) (hq : legal first (s.a₀ x + s.A x z) q) :
    let a := s.a₀ x + s.A x z
    let h := G x (Eliminate.H m z)
    ((Restore.accident s.D (s.F₀ x) (s.F₁ x) (s.present x) T (left first a h)
        (right first a h) (c₀ first h) (c₁ first h) q).card : ℚ) / Fintype.card E ≤
      ((S (R+free first):ℚ) + 2 + L * (if first then 4 else 2)) / Fintype.card E :=
  ReplyEvent.charge hok (s.lists x) q hq

end CST2.FoldStage
#print axioms CST2.FoldStage.diagonal
#print axioms CST2.FoldStage.mass
#print axioms CST2.FoldStage.fresh
