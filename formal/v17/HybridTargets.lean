import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card

/-!
CST3 starting states, Appendix D.3. Index masks are represented in the
bit order in which the low bits of the index are XORed into the state.
The arbitrary permutation between this order and a machine word layout
does not change the counts. A level is described by the log of its size.
-/
open Finset
open scoped Classical
noncomputable section
namespace CST2.HybridTargets
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

abbrev State := Fin (2^256)

/-- List the depths (as viewed from the root) of all three complete
trees in decreasing order, including both roots and leaves. -/
def depths : List ℕ :=
  (List.range 17).reverse.flatMap fun h =>
    ([16,15,13].filter (fun n : ℕ => decide (h ≤ n))).map (fun _ => h)

abbrev Level := Fin depths.length

def depth (i : Level) := depths.get i

theorem levels : depths.length = 47 := by decide

theorem ordered {i j : Level} (hij : i < j) : depth j ≤ depth i := by
  have h : depths.Pairwise (fun a b => b ≤ a) := by decide
  exact List.pairwise_iff_get.mp h i j hij

theorem limit (i : Level) : depth i ≤ 256 := by
  have h : ∀ d ∈ depths, d ≤ 256 := by decide
  exact h _ (List.get_mem _ _)

theorem nodes : (∑ i : Level, 2 ^ depth i : ℕ) = 212989 := by
  rw [← Fin.sum_ofFn]
  change (List.ofFn ((fun d : ℕ => (2:ℕ)^d) ∘ depth)).sum = _
  rw [← List.map_ofFn]
  have h : List.ofFn depth = depths := List.ofFn_get _
  rw [h]
  decide

def shift (a : State) (u : ℕ) : State :=
  ⟨(a.val ^^^ u) % 2^256, Nat.mod_lt _ (by decide)⟩

def coset (i : Level) (a : State) : Finset State :=
  (range (2 ^ depth i)).image (shift a)

theorem shift_val (a : State) {u : ℕ} (h : u < 2^256) :
    (shift a u).val = a.val ^^^ u :=
  Nat.mod_eq_of_lt (Nat.xor_lt_two_pow a.isLt h)

theorem small {i : Level} {u : ℕ} (h : u ∈ range (2 ^ depth i)) : u < 2^256 :=
  (mem_range.mp h).trans_le (Nat.pow_le_pow_right (by decide) (limit i))

theorem undo (a : State) {u : ℕ} (h : u < 2^256) : shift (shift a u) u = a := by
  apply Fin.ext
  rw [shift_val _ h, shift_val _ h, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem width (i : Level) (a : State) : (coset i a).card = 2 ^ depth i := by
  have inj : Set.InjOn (shift a) ↑(range (2 ^ depth i)) := by
    intro u hu v hv e
    have eq := congrArg Fin.val e
    rw [shift_val a (small (i:=i) hu), shift_val a (small (i:=i) hv)] at eq
    have r := congrArg (fun z => a.val ^^^ z) eq
    simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] using r
  exact (card_image_of_injOn inj).trans (card_range _)

theorem member_swap (i : Level) (a b : State) :
    a ∈ coset i b ↔ b ∈ coset i a := by
  have aux : ∀ x y, x ∈ coset i y → y ∈ coset i x := by
    intro x y hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨u,hu,undo _ (small (i:=i) hu)⟩
  exact ⟨aux a b, aux b a⟩

theorem coset_cross {i j : Level} (hij : i < j) {a b x : State}
    (ha : x ∈ coset i a) (hb : x ∈ coset j b) : b ∈ coset i a := by
  obtain ⟨u,hu,h₁⟩ := mem_image.mp ha
  obtain ⟨v,hv,h₂⟩ := mem_image.mp hb
  have hv' : v < 2 ^ depth i := (mem_range.mp hv).trans_le
    (Nat.pow_le_pow_right (by decide) (ordered hij))
  have hc := Nat.xor_lt_two_pow (mem_range.mp hu) hv'
  refine mem_image.mpr ⟨u ^^^ v, mem_range.mpr hc, ?_⟩
  calc
    _ = shift (shift a u) v := by
        apply Fin.ext
        rw [shift_val _ (small (i:=i) (mem_range.mpr hc)),
          shift_val _ (small (i:=j) hv),shift_val _ (small (i:=i) hu),Nat.xor_assoc]
    _ = b := by rw [h₁,← h₂, undo _ (small (i:=j) hv)]

variable (iv : State) (base : Level → State)

def earlier (i : Level) : Finset Level := univ.filter (· < i)

def forbidden (i : Level) : Finset State :=
  coset i iv ∪ (earlier i).biUnion (fun j => coset j (base j))

def starts : Finset State :=
  insert iv (univ.biUnion (fun j => coset j (base j)))

/-- The current base is not needed to compute its forbidden set. -/
theorem visible (other : Level → State) (i : Level) (h : ∀ j, j < i → base j = other j) :
    forbidden iv base i = forbidden iv other i := by
  unfold forbidden
  congr 1
  ext x
  simp only [mem_biUnion]
  exact exists_congr fun j => and_congr_right fun hj => by rw [h j (mem_filter.mp hj).2]

theorem forbidden_card (i : Level) : (forbidden iv base i).card ≤ 212990 := by
  have hi : i ∉ earlier i := by simp [earlier]
  calc
    _ ≤ (coset i iv).card + ((earlier i).biUnion (fun j => coset j (base j))).card :=
        card_union_le _ _
    _ ≤ 2 ^ depth i + ∑ j ∈ earlier i, 2 ^ depth j := by
        rw [width]
        exact Nat.add_le_add_left
          (card_biUnion_le.trans (sum_le_sum fun j _ => (width j _).le)) _
    _ = ∑ j ∈ insert i (earlier i), 2 ^ depth j := by rw [sum_insert hi]
    _ ≤ ∑ j : Level, 2 ^ depth j := sum_le_sum_of_subset (subset_univ _)
    _ ≤ 212990 := by rw [nodes]; decide

theorem starts_le : (starts iv base).card ≤ 212990 := by
  calc
    _ ≤ (univ.biUnion (fun j => coset j (base j))).card + 1 := card_insert_le _ _
    _ ≤ (∑ j : Level, 2 ^ depth j) + 1 :=
       Nat.add_le_add_right (card_biUnion_le.trans (sum_le_sum fun j _ => (width j _).le)) _
    _ = 212990 := by rw [nodes]

theorem disjoint_levels (ok : ∀ i, base i ∉ forbidden iv base i)
    {i j : Level} (hij : i < j) : Disjoint (coset i (base i)) (coset j (base j)) := by
  apply disjoint_left.mpr
  intro x hi hj
  exact ok j (mem_union_right _ (mem_biUnion.mpr
    ⟨i,mem_filter.mpr ⟨mem_univ _,hij⟩,coset_cross hij hi hj⟩))

theorem starts_eq (ok : ∀ i, base i ∉ forbidden iv base i) : (starts iv base).card = 212990 := by
  have h : iv ∉ univ.biUnion (fun j => coset j (base j)) := by
    intro hi
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hi
    exact ok j (mem_union_left _ ((member_swap j _ _).mp hj))
  have dis : (↑(univ : Finset Level) : Set Level).PairwiseDisjoint (fun j => coset j (base j)) := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with lt|gt
    · exact disjoint_levels iv base ok lt
    · exact (disjoint_levels iv base ok gt).symm
  unfold starts
  rw [card_insert_of_notMem h,card_biUnion dis]
  simp only [width,nodes]

end CST2.HybridTargets
#print axioms CST2.HybridTargets.levels
#print axioms CST2.HybridTargets.ordered
#print axioms CST2.HybridTargets.limit
#print axioms CST2.HybridTargets.nodes
#print axioms CST2.HybridTargets.shift_val
#print axioms CST2.HybridTargets.small
#print axioms CST2.HybridTargets.undo
#print axioms CST2.HybridTargets.width
#print axioms CST2.HybridTargets.member_swap
#print axioms CST2.HybridTargets.coset_cross
#print axioms CST2.HybridTargets.visible
#print axioms CST2.HybridTargets.forbidden_card
#print axioms CST2.HybridTargets.starts_le
#print axioms CST2.HybridTargets.disjoint_levels
#print axioms CST2.HybridTargets.starts_eq