import MerkleUnique

/-! First-read causality for extracted Merkle tables. Resampling a whole
oracle coordinate cannot change the prefix at the query, nor the prefix
at any earlier registration. The two later execution paths may differ. -/
open scoped Classical
noncomputable section
namespace RationalSwitch.Merkle
open Journal Joint Compose
variable {I H R : Type} {A : I → Type} [DecidableEq I]
variable {spec : Layout A} {p : Program A H R}

theorem trace_update_before (p : Program A H R) (w : Tape A)
    (i : I) (a : A i) {u : I} (hu : u = i ∨ u ∈ earlier (calls p w) i) :
    tracePrefix (Function.update w i a) (earlier (calls p (Function.update w i a)) u) =
      tracePrefix w (earlier (calls p w) u) := by
  have stable : earlier (calls p (Function.update w i a)) u = earlier (calls p w) u := by
    rcases hu with rfl | hu
    · exact (adaptive p w _ a).1
    have seen : u ∈ earlier (calls p (Function.update w i a)) i := by
      rw [(adaptive p w i a).1]
      exact hu
    rw [← Journal.nested seen, (adaptive p w i a).1, Journal.nested hu]
  rw [stable]
  apply List.map_congr_left
  intro j hj
  have prev : j ∈ earlier (calls p w) i := by
    rcases hu with rfl | hu
    · exact hj
    exact (first_iff _ _ _).mpr (lt_trans ((first_iff _ _ _).mp hj)
      ((first_iff _ _ _).mp hu))
  simp only [Function.update_of_ne (before_ne prev)]

namespace Machine
variable (m : Machine spec p)

theorem snapshot_update (w : Tape A) (i : I) (a : A i) :
    m.snapshotAt (Function.update w i a) i = m.snapshotAt w i :=
  congrArg m.snapshot (trace_update_before p w i a (Or.inl rfl))

theorem registered_update {w : Tape A} {i u : I} {t : Bool} {d : Digest}
    (hu : u = i ∨ u ∈ earlier (calls p w) i) (reg : m.registered w u t d) (a : A i) :
    m.registered (Function.update w i a) u t d := by
  refine ⟨?_,reg.2⟩
  rcases hu with rfl | hu
  · exact (adaptive p w _ a).2.mpr reg.1
  apply first_seen (i := i)
  rw [(adaptive p w i a).1]
  exact hu

theorem recover_update (w : Tape A) (i : I) (a : A i) (t : Bool) (d : Digest) (pos : ℕ) :
    m.recover (Function.update w i a) i t d pos = m.recover w i t d pos :=
  m.recover_prefix (trace_update_before p w i a (Or.inl rfl)) t d pos

/-- The table chosen before resampling agrees with every later successful
opening in a branch without a stop, including for earlier registrations. -/
theorem recover_branch {w : Tape A} {i u : I} {t : Bool} {d : Digest}
    {pos : ℕ} {data : List Block} (hu : u = i ∨ u ∈ earlier (calls p w) i)
    (reg : m.registered w u t d) (a : A i)
    (ns : ∀ j, ¬ m.stop (Function.update w i a) j)
    (opened : Opened m.compact t d (Journal.log spec p (Function.update w i a)).raw
      (m.entry (Function.update w i a)) pos data) :
    m.recover w u t d pos = some data := by
  rw [← m.recover_prefix (trace_update_before p w i a hu) t d pos]
  exact m.recover_exact ns (m.registered_update hu reg a) opened

theorem openings_update_eq {w : Tape A} {i u : I} {t : Bool} {d : Digest}
    {pos : ℕ} {x y : List Block} (hu : u = i ∨ u ∈ earlier (calls p w) i)
    (reg : m.registered w u t d) (a b : A i)
    (na : ∀ j, ¬ m.stop (Function.update w i a) j)
    (nb : ∀ j, ¬ m.stop (Function.update w i b) j)
    (ax : Opened m.compact t d (Journal.log spec p (Function.update w i a)).raw
      (m.entry (Function.update w i a)) pos x)
    (by' : Opened m.compact t d (Journal.log spec p (Function.update w i b)).raw
      (m.entry (Function.update w i b)) pos y) :
    x = y :=
  Option.some.inj ((m.recover_branch hu reg a na ax).symm.trans (m.recover_branch hu reg b nb by'))

end Machine
end RationalSwitch.Merkle
