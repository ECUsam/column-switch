import ClockAlign

/-! The simulator never takes a claimed list of fresh calls. Its
permutation subsequence is the first-occurrence projection of the
ordered journal including compression work and repeated queries. -/
noncomputable section
open scoped Classical
open Finset
namespace RationalSwitch.Clock
open Compose Joint Prefix
set_option maxHeartbeats 1800000
set_option maxRecDepth 4800
variable {I R T : Type} {A S V : I → Type} [DecidableEq I]
variable {spec : Journal.Layout A} (ch : Channels spec S V) (t : ℚ)
variable (w : Tape A) (finish : List (Sigma V) → R → T)

variable (q : Plan V R)

def journal := Journal.stopped spec t q.current (physical ch t q (start I))

def visibleLog := Merkle.tracePrefix (visibleAt ch w) (Journal.calls (journal ch t q) w)

theorem sync (hi : t ≤ 2^128) :
    simulate (split ch t q w).2 [] (strategy ch t finish q (split ch t q w).1) =
      (finish (visibleLog ch t w q) ((journal ch t q).run w), freshList spec (journal ch t q) w) := by
  have h := align ch t w finish hi q (start I) [] (ch.pool w).2
    (by simp [ordered, start]) (fun _ _ => rfl)
  rw [outcome, List.nil_append, show (start I).seen = ∅ from rfl, chosen_empty] at h
  unfold visibleLog journal
  rw [uncapped]
  exact h

theorem order (hi : t ≤ 2^128) :
    (simulate (split ch t q w).2 [] (strategy ch t finish q (split ch t q w).1)).2 =
      freshList spec (journal ch t q) w :=
  congrArg Prod.snd (sync ch t w finish q hi)

theorem result (hi : t ≤ 2^128) :
    (simulate (split ch t q w).2 [] (strategy ch t finish q (split ch t q w).1)).1 =
      finish (visibleLog ch t w q) ((journal ch t q).run w) :=
  congrArg Prod.fst (sync ch t w finish q hi)

end RationalSwitch.Clock

