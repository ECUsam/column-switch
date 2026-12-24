import MerkleState
import MerklePrefix

/-! The parse field of Execution, with the identical adaptive program and
ordered history used by Journal. No conditional probability estimate,
payload lookahead or target count is required from its caller. -/
open Finset
open scoped Classical
noncomputable section
namespace RationalSwitch.Merkle
open Journal Joint Compose

variable {I H R O C X M : Type} {A : I → Type} [DecidableEq I]
variable {spec : Layout A} {p : Program A H R}
namespace Machine

variable (m : Machine spec p)

def operation (xs : List (Sigma A)) (i : I) := m.classify (m.history xs) (m.query i)

def stop (w : Tape A) (i : I) : Prop :=
  let l := calls p w
  let xs := tracePrefix w (earlier l i)
  i ∈ l ∧ (spec.code i).isRaw ∧
    (m.snapshot xs).hazard (m.operation xs i) (spec.word w i)

theorem registered_bound (w : Tape A) (i : I) (b : Bool) :
    ((m.snapshot (tracePrefix w (earlier (calls p w) i))).registered b).card ≤
      (Journal.log spec p w).prior i := by
  let l := calls p w
  unfold snapshot
  dsimp only [addresses]
  rw [prefix_keys]
  refine card_image_le.trans ((card_filter_le _ _).trans ?_)
  let K := l.toFinset.filter (fun j => (spec.code j).isKey)
  let U := l.toFinset.filter (fun j => spec.code j = .external)
  apply le_trans _ (card_union_le K U)
  apply card_le_card
  intro j hj
  obtain ⟨past, tag⟩ := mem_filter.mp hj
  have hmem : j ∈ l.toFinset := List.mem_toFinset.mpr
    (first_seen (List.mem_toFinset.mp past))
  rcases tag with h | h
  · exact mem_union_left _ (mem_filter.mpr ⟨hmem,h⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨hmem,h⟩)

theorem active_bound (w : Tape A) (i : I) (o : Op) :
    ((m.snapshot (tracePrefix w (earlier (calls p w) i))).regs o).card ≤
      (Journal.log spec p w).prior i := by
  unfold Snapshot.regs
  split
  · split
    · exact m.registered_bound _ _ _
    · exact Nat.zero_le _
  · exact Nat.zero_le _

theorem past_subset (w : Tape A) (i : I) :
    (m.snapshot (tracePrefix w (earlier (calls p w) i))).past ⊆
      (Journal.log spec p w).raw.filter fun j =>
        (Journal.log spec p w).clock j < (Journal.log spec p w).clock i := by
  unfold snapshot
  dsimp only [addresses]
  rw [prefix_keys]
  intro j hj
  obtain ⟨hmem, tag⟩ := mem_filter.mp hj
  have prev := List.mem_toFinset.mp hmem
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨List.mem_toFinset.mpr (first_seen prev),tag⟩,
    (first_iff _ _ _).mp prev⟩

variable [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

def parser : Parser A Digest (List (Sigma A)) R where
  program := annotate p []
  parse i xs :=
    if (spec.code i).isRaw then some ((m.snapshot xs).frame (m.operation xs i) (spec.draw i))
    else none

theorem frame_eq (w : Tape A) (i : I) :
    m.parser.frame w i =
      let l := calls p w
      let xs := tracePrefix w (earlier l i)
      if i ∈ l ∧ (spec.code i).isRaw
      then some ((m.snapshot xs).frame (m.operation xs i) (spec.draw i)) else none := by
  by_cases h : i ∈ calls p w
  · simp [Parser.frame,parser,before,h]
  · simp [Parser.frame,parser,before,h]

/-- The sole identifications connect the simulated fields to computed data
of the same strategy. Both are definitional for the canonical construction. -/
theorem parses (s : Simulation A O C X M) (c : Bool) (hc : m.compact = c)
    (hlog : ∀ w, s.log w = Journal.log spec p w)
    (hst : ∀ w i, (s.run w).stop i ↔ m.stop w i) : m.parser.Parses s (bases c) := by
  intro w i
  rw [m.frame_eq, hlog]
  dsimp only
  by_cases h : i ∈ calls p w ∧ (spec.code i).isRaw
  · rw [ite_eq_left h]
    refine ⟨mem_filter.mpr ⟨List.mem_toFinset.mpr h.1, h.2⟩, m.past_subset w i,
      m.active_bound w i _, ?_, ?_⟩
    · subst c
      exact union_card _ _ _
    · intro hs
      exact Snapshot.covering _ (spec.draw i) ((hst w i).mp hs).2.2
  · rw [ite_eq_right h]
    constructor
    · intro hm
      exact h ⟨List.mem_toFinset.mp (mem_filter.mp hm).1, (mem_filter.mp hm).2⟩
    · intro hs
      obtain ⟨ha,hb,_⟩ := (hst w i).mp hs
      exact h ⟨ha,hb⟩

end Machine
end RationalSwitch.Merkle
