import JointReplay

/-!
Forbidden capacities in the online permutation simulation. Edges are stored
most recent first in their original forward orientation. The pinned graph
of an inverse observation reverses their orientation. An input which cannot
be reached contributes only its input capacity. A reachable one adds at
most the output capacity because its input is already marked.
-/
open Finset
open scoped Classical
noncomputable section
namespace RationalSwitch.Joint
open Compose

variable {R K D : Type}

structure Frontier (K : Type) where
  reachable : Finset K
  inputs : Finset K

namespace Frontier

def blocked (s : Frontier K) : Finset K := s.reachable ∪ s.inputs

def next (s : Frontier K) (a b : K) : Frontier K :=
  ⟨if a ∈ s.reachable then insert b s.reachable else s.reachable, insert a s.inputs⟩

theorem step (s : Frontier K) (a b : K) :
    (s.next a b).blocked =
      insert (if a ∈ s.reachable then b else a) s.blocked := by
  ext z
  by_cases h : a ∈ s.reachable
  · by_cases e : z = a
    · simp [e, blocked, next, h]
    · simp [blocked, next, h]
  · simp [blocked, next, h]

def scan (zero : K) : List ((R × K) × (R × K)) → Frontier K
  | [] => ⟨{zero}, ∅⟩
  | edge :: tail => (scan zero tail).next edge.1.2 edge.2.2

theorem bounded (zero : K) (log : List ((R × K) × (R × K))) :
    zero ∈ (scan zero log).blocked ∧ (scan zero log).blocked.card ≤ log.length + 1 := by
  induction log with
  | nil => simp [scan, blocked]
  | cons e log ih =>
    rw [scan, step, List.length_cons]
    exact ⟨mem_insert_of_mem ih.1, (card_insert_le _ _).trans (Nat.succ_le_succ ih.2)⟩

end Frontier

theorem exposed_count (g : Finset (D × D)) (π : Equiv.Perm D)
    (pins : ∀ p ∈ g, π p.1 = p.2) : exposed g = g.card := by
  have hinj : Set.InjOn Prod.snd (↑g : Set (D × D)) := by
    intro p hp q hq h
    exact Prod.ext (π.injective ((pins p hp).trans (h.trans (pins q hq).symm))) h
  rw [exposed, card_image_of_injOn hinj]

def direction (backward : Bool) : Equiv.Perm (D × D) :=
  if backward then Equiv.prodComm _ _ else Equiv.refl _

/-- The oriented ordered log can be mapped into the pinned graph by either
the identity or a reversal of all edges. Its order is used only by scan. -/
theorem ordered_count {Ω : Type} [Fintype R] [Fintype K] {l : Finset Ω}
    (e : Exposure Ω R K) (pins : e.Pinned l) (hl : l.Nonempty)
    (order : List ((R × K) × (R × K))) (once : order.Nodup)
    (backward : Bool)
    (agrees : order.toFinset.image (direction backward) = e.edges) : e.used = order.length := by
  obtain ⟨x, hx⟩ := hl
  rw [Exposure.used, exposed_count e.edges (e.view x).1 ((pins x).mp hx).2,
    ← agrees, card_image_of_injective _ (direction backward).injective, List.toFinset_card_of_nodup once]

variable {I : Type}

theorem within {t : ℚ} (l : History I) (ok : l.Valid t) {i : I} (hi : i ∈ l.perm) :
    l.earlier l.perm i + 1 ≤ t := by
  have lt : (l.perm.filter (fun j => l.clock j < l.clock i)).card < l.perm.card := by
    apply card_lt_card
    exact ⟨filter_subset _ _, fun h => (lt_irrefl _) (mem_filter.mp (h hi)).2⟩
  have hperm : l.earlier l.perm i + 1 ≤ l.P := by
    rw [History.earlier, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, History.P]
    exact_mod_cast lt
  exact hperm.trans (le_trans
    (le_add_of_nonneg_left (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) :
      l.P ≤ l.M + l.D + l.P)
    (le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _ : (0 : ℚ) ≤ l.U)) ok.budget))

namespace Replay

variable {O C X M Ω : Type} [DecidableEq I] {A : I → Type}
    {s : Simulation A O C X M} {real : Ω → Transcript O C X M} {t : ℚ}
    {l : Finset Ω} {u : Finset (Tape A)} {paid : Finset I}

/-- A constructor for the charged replay node from an ordered distinct
graph and a valid ledger. Neither a cardinality bound on the blocked set
nor a separate depth bound is an input. -/
theorem orderedEdge [Fintype R] [Fintype K]
    (e : Exposure Ω R K) (b : Tape A → R × K) (zero : K)
    (hl : l.Nonempty) (hu : u.Nonempty)
    (pins : e.Pinned l) (order : List ((R × K) × (R × K))) (once : order.Nodup)
    (backward : Bool)
    (agrees : order.toFinset.image (direction backward) = e.edges)
    (rows : RowSplit u b e.available (Frontier.scan zero order).blocked)
    (i : I) (new : i ∉ paid)
    (valid : ∀ w ∈ u, (s.log w).Valid t)
    (recorded : ∀ w ∈ u, i ∈ (s.log w).perm ∧ (s.log w).earlier (s.log w).perm i = e.used)
    (next : ∀ z : R × K, z.2 ∉ (Frontier.scan zero order).blocked →
      (fibre l e.answer z).Nonempty → (fibre u b z).Nonempty →
      Replay s real t (fibre l e.answer z) (fibre u b z) (insert i paid)) :
    Replay s real t l u paid := by
  obtain ⟨busy, count⟩ := Frontier.bounded zero order
  refine .edge e b _ pins rows ⟨zero, busy⟩ ?_ ?_ i new recorded next
  · rw [ordered_count e pins hl order once backward agrees]
    exact_mod_cast count
  · obtain ⟨w, hw⟩ := hu
    rw [← (recorded w hw).2]
    exact within (s.log w) (valid w hw) (recorded w hw).1

end Replay
end RationalSwitch.Joint
