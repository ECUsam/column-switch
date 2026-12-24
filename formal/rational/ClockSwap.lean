import PrefixJournal

/-!
Reorder address-indexed seeds into chronological order. Each branch can
depend on the full seed read at the current address. The reverse traversal
recovers that branch by inspecting the same seed at its final clock tick.
Unused randomness is retained, including the old content of every tick.
-/
noncomputable section
namespace RationalSwitch.Clock
open Prefix Joint

abbrev Pool (I : Type) := (I → Seed) × Coins
abbrev Survey (I : Type) := Program (fun _ : I => Seed) Unit Unit

variable {I : Type} [DecidableEq I]

def exchange (i : I) (t : Tick) (x : Pool I) : Pool I :=
  (Function.update x.1 i (x.2 t), Function.update x.2 t (x.1 i))

theorem exchange_twice (i : I) (t : Tick) : Function.Involutive (exchange i t) := by
  intro x
  simp [exchange]

def swap (i : I) (t : Tick) : Equiv.Perm (Pool I) where
  toFun := exchange i t
  invFun := exchange i t
  left_inv := exchange_twice i t
  right_inv := exchange_twice i t

theorem swap_at (i : I) (t : Tick) (x : Pool I) :
    (swap i t x).2 t = x.1 i := by
  exact Function.update_self _ _ _

theorem swap_other (i : I) (t : Tick) (x : Pool I) {j : I} (h : j ≠ i) :
    (swap i t x).1 j = x.1 j := Function.update_of_ne h _ _

theorem swap_tick (i : I) (t : Tick) (x : Pool I) {s : Tick} (h : s ≠ t) :
    (swap i t x).2 s = x.2 s := Function.update_of_ne h _ _

/-- A permutation that leaves all earlier clock coordinates intact. -/
structure Schedule (I : Type) (n : ℕ) where
  perm : Equiv.Perm (Pool I)
  earlier : ∀ (x : Pool I) (t : Tick), t.val < n → (perm x).2 t = x.2 t

namespace Schedule
variable {n : ℕ}

def idle (I : Type) (n : ℕ) : Schedule I n :=
  ⟨Equiv.refl _, fun _ _ _ => rfl⟩

omit [DecidableEq I] in
theorem inverse_earlier (p : Schedule I n) (x : Pool I) (t : Tick) (ht : t.val < n) :
    (p.perm.symm x).2 t = x.2 t := by
  have h := p.earlier (p.perm.symm x) t ht
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

def choose (t : Tick) (next : Seed → Schedule I (t.val+1)) :
    Equiv.Perm (Pool I) where
  toFun x := (next (x.2 t)).perm x
  invFun y := (next (y.2 t)).perm.symm y
  left_inv x := by
    change (next (((next (x.2 t)).perm x).2 t)).perm.symm ((next (x.2 t)).perm x) = x
    rw [(next (x.2 t)).earlier x t (Nat.lt_succ_self _), Equiv.symm_apply_apply]
  right_inv y := by
    change (next (((next (y.2 t)).perm.symm y).2 t)).perm ((next (y.2 t)).perm.symm y) = y
    rw [(next (y.2 t)).inverse_earlier y t (Nat.lt_succ_self _), Equiv.apply_symm_apply]

def read (i : I) (t : Tick) (next : Seed → Schedule I (t.val+1)) : Schedule I t.val where
  perm := (swap i t).trans (choose t next)
  earlier x s hs := by
    change ((next ((swap i t x).2 t)).perm (swap i t x)).2 s = x.2 s
    rw [(next _).earlier _ _ (Nat.lt_succ_of_lt hs), swap_tick i t x (Fin.ne_of_val_ne hs.ne)]

theorem read_apply (i : I) (t : Tick) (next : Seed → Schedule I (t.val+1)) (x : Pool I) :
    (read i t next).perm x = (next (x.1 i)).perm (swap i t x) := by
  change (next ((swap i t x).2 t)).perm (swap i t x) = _
  rw [swap_at]

end Schedule

def route : Survey I → Finset I → (n : ℕ) → Schedule I n
  | .done _, _, n => .idle I n
  | .ask i _ next, seen, n =>
    if h : i ∉ seen ∧ n < 2^128 then
      Schedule.read i ⟨n,h.2⟩ (fun a => route (next a) (insert i seen) (n+1))
    else .idle I n

def pack (q : Survey I) (seen : Finset I) (n : ℕ) : Equiv.Perm (Pool I) :=
  (route q seen n).perm

theorem pack_done (seen : Finset I) (n : ℕ) (pool : Pool I) :
    pack (.done ()) seen n pool = pool := by
  rw [pack, route]
  rfl

theorem pack_ask (i : I) (next : Seed → Survey I) (seen : Finset I) (n : ℕ)
    (pool : Pool I) (fresh : i ∉ seen) (small : n < 2^128) :
    pack (.ask i () next) seen n pool =
      pack (next (pool.1 i)) (insert i seen) (n+1) (swap i ⟨n,small⟩ pool) := by
  rw [pack, route, dite_eq_left ⟨fresh,small⟩, Schedule.read_apply]
  rfl

theorem pack_earlier (q : Survey I) (seen : Finset I) (n : ℕ) (pool : Pool I)
    (t : Tick) (ht : t.val < n) : (pack q seen n pool).2 t = pool.2 t :=
  (route q seen n).earlier pool t ht

theorem pack_at (i : I) (next : Seed → Survey I) (seen : Finset I) (n : ℕ)
    (pool : Pool I) (fresh : i ∉ seen) (small : n < 2^128) :
    (pack (.ask i () next) seen n pool).2 ⟨n,small⟩ = pool.1 i := by
  rw [pack_ask i next seen n pool fresh small, pack_earlier _ _ _ _ _ (Nat.lt_succ_self n),
    swap_at]

end RationalSwitch.Clock
