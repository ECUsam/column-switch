import ClockPhysical

/-! Simulating the public policy produces exactly the physical result,
the full visible transcript, and the permutation subsequence in order.
The equality holds for each tape, before any conditioning. -/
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

def reserveOK (s : State I) (pool : Pool I) :=
  ∀ i, i ∉ s.seen → pool.1 i = (ch.unpack i (w i)).2.1

theorem remaining {s : State I} {pool : Pool I} (good : reserveOK ch w s pool)
    (i : I) (j : Tick) (b : Bool) (x y : Point) :
    reserveOK ch w (edge s i b x y) (swap i j pool) := by
  intro k hk
  have h : k ≠ i ∧ k ∉ s.seen := by simpa [edge] using hk
  exact (swap_other i j pool h.1).trans (good k h.2)

theorem timing {s : State I} {pool : Pool I} (good : reserveOK ch w s pool)
    {i : I} {b : Bool} {x : Point} (ok : legal spec t s i b x)
    (bound : s.graph.length < 2^128) (next : Seed → Survey I) :
    step s.graph b x (pack (.ask i () next) (used spec s) s.graph.length pool).2 =
      sample s.graph b x (ch.unpack i (w i)).2.1 := by
  have new : i ∉ used spec s := fun h => ok.2.1 (mem_filter.mp h).1
  rw [step, dite_eq_left bound, pack_at i next _ _ _ new bound, good i ok.2.1]
  rfl

theorem simulate_query (s : State I) (v : Coins) (i : I) (b : Bool) (x : Point)
    (next : Point → Policy I T) (fresh : freeQuery (edges s.graph b) x) :
    simulate v s.graph (.ask i b x next) =
      let y := step s.graph b x v
      push i (simulate v (edge s i b x y).graph (next y)) := by
  rw [simulate, dite_eq_left fresh]
  rfl

theorem align (hi : t ≤ 2^128) (q : Plan V R) (s : State I) (xs : List (Sigma V))
    (pool : Pool I) (ord : ordered s) (good : reserveOK ch w s pool) :
    simulate (pack (survey ch t (ch.pool w).1 q s) (used spec s) s.graph.length pool).2
        s.graph (publicRun ch t (ch.pool w).1 finish q s xs) =
      outcome ch w finish s xs (physical ch t q s) := by
  induction q generalizing s xs pool with
  | done r =>
    rw [physical, publicRun, done_result, simulate]
  | read r i next ih =>
    rw [physical, publicRun, survey]
    by_cases ok : ordinary spec t s i
    · rw [ite_eq_left ok, ite_eq_left ok, ite_eq_left ok, read_result ch t w finish _ _ _ _ ok,
        ← used_read t ok]
      exact ih _ _ _ pool (visit_ordered s i ord)
        (fun j hj => good j (fun h => hj (mem_insert_of_mem h)))
    · rw [ite_eq_right ok, ite_eq_right ok, ite_eq_right ok, done_result, simulate]
  | query r i b x next ih =>
    rw [physical, publicRun, survey]
    by_cases fresh : freeQuery (edges s.graph b) x
    · rw [dite_eq_left fresh, dite_eq_left fresh, dite_eq_left fresh]
      by_cases ok : legal spec t s i b x
      · have lt := small spec t s i ok ord hi
        have new : i ∉ used spec s := fun h => ok.2.1 (mem_filter.mp h).1
        let y := sample s.graph b x (ch.unpack i (w i)).2.1
        have ho := edge_ordered s i b x y ord ok.2.1
        have hr := remaining ch w good i ⟨_,lt⟩ b x y
        rw [ite_eq_left ok, ite_eq_left ok, ite_eq_left ok,
          query_result ch t w finish _ _ _ _ ok, simulate_query _ _ _ _ _ _ fresh,
          timing ch t w good ok lt, pack_ask _ _ _ _ _ new lt, good i ok.2.1,
          ← used_query t ok y]
        exact congrArg (push i) (ih _ y _ _ _ ho hr)
      · rw [ite_eq_right ok, ite_eq_right ok, ite_eq_right ok, done_result, simulate]
    · rw [dite_eq_right fresh, dite_eq_right fresh, dite_eq_right fresh]
      exact ih _ _ _ _ _ ord good

end RationalSwitch.Clock

