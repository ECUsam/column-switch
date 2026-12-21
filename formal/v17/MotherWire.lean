import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Exact worst-case commitment and opening lengths for the RS-mother profiles.
A full binary tree of depth h has leaves indexed by their h path bits, with
the root decision in the low bit. This is a relabelling by bit reversal.
Queries may repeat. The proof charges the distinct leaves and exactly the
unoccupied children of occupied parents. Hash values play no role.
-/

open Finset
namespace CST2.MotherWire

structure Table where
  depth : ℕ
  draws : ℕ
  width : ℕ
  positive : 0 < draws
  fits : draws ≤ 2 ^ depth
  wide : 32 ≤ width

abbrev Queries (t : Table) := Fin t.draws → Fin (2 ^ t.depth)

variable {t : Table}

def occupied (q : Queries t) (j : ℕ) : Finset ℕ :=
  univ.image fun i => (q i).val % (2 ^ j)

def slots (q : Queries t) (j : ℕ) : Finset ℕ :=
  occupied q j ∪ (occupied q j).image (· + 2 ^ j)

def frontier (q : Queries t) (j : ℕ) : Finset ℕ :=
  slots q j \ occupied q (j + 1)

lemma occupied_range (q : Queries t) (j : ℕ) : occupied q j ⊆ range (2 ^ j) := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  exact mem_range.mpr (Nat.mod_lt _ (Nat.pow_pos (by decide)))

lemma occupied_root (q : Queries t) : (occupied q 0).card = 1 := by
  apply Nat.le_antisymm
  · simpa only [card_range, pow_zero] using card_le_card (occupied_range q 0)
  · let i : Fin t.draws := ⟨0, t.positive⟩
    exact card_pos.mpr ⟨(q i).val % 2 ^ 0, mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩

lemma occupied_leaves (q : Queries t) :
    occupied q t.depth = univ.image (fun i => (q i).val) := by
  unfold occupied
  exact congrArg (fun f : Fin t.draws → ℕ => univ.image f)
    (funext fun i => Nat.mod_eq_of_lt (q i).isLt)

lemma occupied_le (q : Queries t) (j : ℕ) :
    (occupied q j).card ≤ min (2 ^ j) t.draws := by
  apply Nat.le_min.mpr
  constructor
  · simpa only [card_range] using card_le_card (occupied_range q j)
  · unfold occupied
    exact card_image_le.trans (by simp)

lemma child_slot (q : Queries t) (j : ℕ) : occupied q (j + 1) ⊆ slots q j := by
  intro x hx
  have xlt := mem_range.mp (occupied_range q (j + 1) hx)
  rw [pow_succ] at xlt
  have parent : x % (2 ^ j) ∈ occupied q j := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨i, mem_univ _, (Nat.mod_mod_of_dvd _
      (show 2 ^ j ∣ 2 ^ (j + 1) by rw [pow_succ]; exact dvd_mul_right _ _)).symm⟩
  apply mem_union.mpr
  by_cases small : x < 2 ^ j
  · rw [Nat.mod_eq_of_lt small] at parent
    exact Or.inl parent
  · have ge : x ≥ 2 ^ j := by omega
    rw [Nat.mod_eq_sub_mod ge, Nat.mod_eq_of_lt (show x - 2 ^ j < 2 ^ j by omega)] at parent
    exact Or.inr (mem_image.mpr ⟨_, parent, Nat.sub_add_cancel ge⟩)

lemma frontier_step (q : Queries t) (j : ℕ) :
    (frontier q j).card + (occupied q (j + 1)).card = 2 * (occupied q j).card := by
  have disj : Disjoint (occupied q j) ((occupied q j).image (· + 2 ^ j)) := by
    apply disjoint_left.mpr
    intro x hx hy
    have lt := mem_range.mp (occupied_range q j hx)
    obtain ⟨y, _, rfl⟩ := mem_image.mp hy
    omega
  rw [frontier, card_sdiff_add_card_eq_card (child_slot q j), slots,
      card_union_of_disjoint disj, card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)]
  omega

lemma frontier_total (q : Queries t) (h : ℕ) :
    (∑ j ∈ range h, (frontier q j).card) + (occupied q h).card =
      1 + ∑ j ∈ range h, (occupied q j).card := by
  induction h with
  | zero => simp [occupied_root]
  | succ j ih =>
    rw [sum_range_succ, sum_range_succ]
    have := frontier_step q j
    omega

/-- Distinct paths whose prefixes saturate every depth simultaneously. -/
def spread (t : Table) : Queries t :=
  fun i => ⟨i.val, i.isLt.trans_le t.fits⟩

lemma spread_occupancy (t : Table) (j : ℕ) :
    (occupied (spread t) j).card = min (2 ^ j) t.draws := by
  apply Nat.le_antisymm (occupied_le _ _)
  have sub : range (min (2 ^ j) t.draws) ⊆ occupied (spread t) j := by
    intro x hx
    have ⟨h₁, h₂⟩ := lt_min_iff.mp (mem_range.mp hx)
    exact mem_image.mpr ⟨⟨x, h₂⟩, mem_univ _, Nat.mod_eq_of_lt h₁⟩
  simpa only [card_range] using card_le_card sub

/-- Recursive presentation of the finite sum for kernel evaluation. -/
def parentCount (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | h + 1 => parentCount s h + min (2 ^ h) s

lemma parent_sum (s h : ℕ) :
    parentCount s h = ∑ j ∈ range h, min (2 ^ j) s := by
  induction h with
  | zero => simp [parentCount]
  | succ j ih => rw [parentCount, ih, sum_range_succ]

def treeBytes (q : Queries t) : ℕ :=
  t.width * (occupied q t.depth).card + 32 * ∑ j ∈ range t.depth, (frontier q j).card

/-- The arithmetic in candidate31.worst_tree_bytes. -/
def worstTree (t : Table) : ℕ :=
  t.width * t.draws + 32 * (1 + parentCount t.draws t.depth - t.draws)

theorem tree_upper (q : Queries t) : treeBytes q ≤ worstTree t := by
  have total := frontier_total q t.depth
  have levels (h : ℕ) : (∑ j ∈ range h, (occupied q j).card) ≤ parentCount t.draws h := by
    induction h with
    | zero => simp [parentCount]
    | succ j ih =>
      rw [sum_range_succ, parentCount]
      exact Nat.add_le_add ih (occupied_le q j)
  specialize levels t.depth
  have leaves := (occupied_le q t.depth).trans (min_le_right _ _)
  have save := Nat.mul_le_mul_left (t.width - 32) leaves
  rw [Nat.mul_sub_right_distrib, Nat.mul_sub_right_distrib] at save
  have width := Nat.mul_le_mul_right (occupied q t.depth).card t.wide
  have width' := Nat.mul_le_mul_right t.draws t.wide
  unfold treeBytes worstTree
  omega

theorem tree_attains (t : Table) : treeBytes (spread t) = worstTree t := by
  have total := frontier_total (spread t) t.depth
  simp only [spread_occupancy, min_eq_right t.fits] at total
  rw [← parent_sum] at total
  unfold treeBytes worstTree
  rw [spread_occupancy, min_eq_right t.fits, ← total, Nat.add_sub_cancel]

structure Schedule where
  rows : ℕ
  terminalLog : ℕ
  tables : List Table

/-- Each table has a 32-byte root and an 8-byte nonce. The remaining terms
count 24-byte extension scalars for the anchors, the two trace-dual replies
and one reply per anchor, eight per switch, and the terminal vector and folds. -/
def fixed (p : Schedule) (anchors : ℕ) : ℕ :=
  40 * p.tables.length + 24 * (anchors + (2 + anchors) * p.rows +
    8 * (p.tables.length - 1) + 2 ^ p.terminalLog + 2 * p.terminalLog)

theorem anchor_increment (p : Schedule) (a : ℕ) :
    fixed p (a + 1) = fixed p a + 24 * (1 + p.rows) := by
  unfold fixed
  rw [← Nat.add_assoc 2 a 1, Nat.add_mul (2 + a) 1 p.rows, Nat.one_mul]
  omega

def wire (p : Schedule) (anchors : ℕ) (q : (t : Table) → Queries t) : ℕ :=
  fixed p anchors + (p.tables.map fun u => treeBytes (q u)).sum

def cap (p : Schedule) (anchors : ℕ) : ℕ :=
  fixed p anchors + (p.tables.map worstTree).sum

theorem two_anchors (p : Schedule) (q : (t : Table) → Queries t) :
    wire p 2 q = wire p 1 q + 24 * (1 + p.rows) ∧
    cap p 2 = cap p 1 + 24 * (1 + p.rows) := by
  have h : fixed p 2 = fixed p 1 + 24 * (1 + p.rows) := anchor_increment p 1
  unfold wire cap
  omega

/-- This bound is sharp in the combinatorial model of arbitrary query
multisets. No assertion about attainable random-oracle outputs is needed. -/
theorem wire_max (p : Schedule) (a : ℕ) :
    (∀ q, wire p a q ≤ cap p a) ∧ wire p a spread = cap p a := by
  unfold wire cap
  constructor
  · intro q
    apply Nat.add_le_add_left
    induction p.tables with
    | nil => exact Nat.le_refl _
    | cons u us ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (tree_upper (q u)) ih
  · simp only [tree_attains]

def table (h s w : ℕ) (pos : 0 < s := by decide)
    (fits : s ≤ 2 ^ h := by decide) (wide : 32 ≤ w := by decide) : Table :=
  ⟨h, s, w, pos, fits, wide⟩

def four (head : Table) : Schedule :=
  ⟨16, 6, [head, table 15 58 192, table 14 30 192, table 13 21 168]⟩

/-- Fast and Blend share lengths and sample counts on both Bear fields. -/
def blend : Schedule := four (table 18 78 128)
def dkt8 : Schedule := four (table 18 72 128)
def dkt4 : Schedule := four (table 17 108 128)
def hybrid : Schedule :=
  ⟨32, 8, [table 16 108 256, table 15 41 192, table 13 32 168]⟩

/-- A packed table has 2^19 quadratic-field entries. Each switch reduces
its row length by eight. -/
def terminalSize (p : Schedule) : ℕ :=
  (2 ^ 19 / p.rows) / 8 ^ (p.tables.length - 1)

theorem terminal_sizes :
    terminalSize blend = 2 ^ blend.terminalLog ∧
    terminalSize dkt8 = 2 ^ dkt8.terminalLog ∧
    terminalSize dkt4 = 2 ^ dkt4.terminalLog ∧
    terminalSize hybrid = 2 ^ hybrid.terminalLog := by decide

theorem fixed_bytes :
    fixed blend 1 = 3736 ∧ fixed blend 2 = 4144 ∧
    fixed dkt8 2 = 4144 ∧ fixed dkt4 2 = 4144 ∧
    fixed hybrid 1 = 9360 ∧ fixed hybrid 2 = 10152 := by decide

theorem worst_bytes :
    cap blend 1 = 94528 ∧ cap blend 2 = 94936 ∧
    cap dkt8 2 = 92248 ∧ cap dkt4 2 = 104920 ∧
    cap hybrid 1 = 102736 ∧ cap hybrid 2 = 103528 := by decide

end CST2.MotherWire

#print axioms CST2.MotherWire.occupied_range
#print axioms CST2.MotherWire.occupied_root
#print axioms CST2.MotherWire.occupied_leaves
#print axioms CST2.MotherWire.occupied_le
#print axioms CST2.MotherWire.child_slot
#print axioms CST2.MotherWire.frontier_step
#print axioms CST2.MotherWire.frontier_total
#print axioms CST2.MotherWire.spread_occupancy
#print axioms CST2.MotherWire.parent_sum
#print axioms CST2.MotherWire.tree_upper
#print axioms CST2.MotherWire.tree_attains
#print axioms CST2.MotherWire.anchor_increment
#print axioms CST2.MotherWire.two_anchors
#print axioms CST2.MotherWire.wire_max
#print axioms CST2.MotherWire.terminal_sizes
#print axioms CST2.MotherWire.fixed_bytes
#print axioms CST2.MotherWire.worst_bytes
