import ClockCompile

/-! The budget guard agrees with the old journal cutoff on every
branch. A physical result includes its ordered visible log. -/
noncomputable section
open scoped Classical
open Finset
namespace RationalSwitch.Clock
open Compose Joint Prefix
set_option maxHeartbeats 1800000
set_option maxRecDepth 4800
variable {I R T : Type} {A S V : I → Type} [DecidableEq I]
variable {spec : Journal.Layout A} (ch : Channels spec S V) (t : ℚ)

theorem fixed (q : Plan V R) (s : State I) (halt : R) :
    Journal.enforce spec t halt (physical ch t q s) s.seen = physical ch t q s := by
  induction q generalizing s with
  | done => rfl
  | read r i next ih =>
    rw [physical]
    split
    · rename_i ok
      have hp := ok.2
      unfold payable at hp
      rw [Journal.enforce, ite_eq_left hp]
      apply congrArg (Program.ask i ())
      exact funext fun a => ih _ (visit s i)
    · rfl
  | query r i b x next ih =>
    rw [physical]
    split
    · split
      · rename_i ok
        have hp := ok.2.2.1
        unfold payable at hp
        rw [Journal.enforce, ite_eq_left hp]
        apply congrArg (Program.ask i ())
        exact funext fun a => ih _ _ (edge s i b x (sample s.graph b x (ch.unpack i a).2.1))
      · rfl
    · exact ih _ _ s

theorem uncapped (q : Plan V R) (halt : R) :
    Journal.stopped spec t halt (physical ch t q (start I)) = physical ch t q (start I) :=
  fixed ch t q (start I) halt

variable (w : Tape A) (finish : List (Sigma V) → R → T)

def visibleAt (i : I) := ch.vis.read i (w i)

def outcome (s : State I) (xs : List (Sigma V)) (p : Program A Unit R) :=
  (finish (xs ++ Merkle.tracePrefix (visibleAt ch w) (Journal.calls p w)) (p.run w),
    firstCalls (chosen spec s.seen) (Journal.calls p w))

omit [DecidableEq I] in
theorem done_result (s : State I) (xs : List (Sigma V)) (r : R) :
    outcome ch w finish s xs (.done r) = (finish xs r, []) := by
  simp only [outcome, Journal.calls, Merkle.tracePrefix, List.map_nil, List.append_nil,
    Program.run, firstCalls]

theorem read_result (s : State I) (xs : List (Sigma V)) (i : I)
    (next : A i → Program A Unit R) (ok : ordinary spec t s i) :
    outcome ch w finish s xs (.ask i () next) =
      outcome ch w finish (visit s i) (xs ++ [⟨i,ch.see i (ch.unpack i (w i)).1 0⟩])
        (next (w i)) := by
  have he : visibleAt ch w i = ch.see i (ch.unpack i (w i)).1 0 :=
    (ch.key i _).trans (ch.plain i (fun hk => ok.1 (Or.inl hk)) _ _ _)
  have hn : ¬ chosen spec s.seen i := fun h => ok.1 h.1
  simp only [outcome, Journal.calls, Program.run, chosen_cons, ite_eq_right hn,
    Merkle.tracePrefix, List.map_cons, he, List.append_assoc, List.singleton_append, visit]

def push (i : I) (z : T × List I) := (z.1, i :: z.2)

theorem query_result (s : State I) (xs : List (Sigma V)) (i : I)
    (next : A i → Program A Unit R) {b : Bool} {x : Point} (ok : legal spec t s i b x) :
    let y := sample s.graph b x (ch.unpack i (w i)).2.1
    outcome ch w finish s xs (.ask i () next) =
      push i (outcome ch w finish (edge s i b x y)
        (xs ++ [⟨i,ch.see i (ch.unpack i (w i)).1 y.1⟩]) (next (w i))) := by
  intro y
  have he : visibleAt ch w i = ch.see i (ch.unpack i (w i)).1 y.1 := by
    rw [visibleAt, ch.key]
    by_cases h : (spec.code i).isKey
    · rw [show y.1 = _ from sample_rate s.graph b x (ch.unpack i (w i)).2.1 (ok.2.2.2 h).2]
    · exact ch.plain i h _ _ _
  have hp : chosen spec s.seen i := ⟨ok.1,ok.2.1⟩
  simp only [outcome, push, Journal.calls, Program.run, chosen_cons, ite_eq_left hp,
    Merkle.tracePrefix, List.map_cons, he, List.append_assoc, List.singleton_append, edge]

end RationalSwitch.Clock

