import StreamCell

/-! A finite, log-independent source for all permitted row sizes.
Each address stores one rate and private uniform digits of every size.
Only the digit for the cardinality of the currently allowed row is used.
This is a probability space, not a proposed implementation of the sampler. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.StreamDraw
open StreamCell PermTape PermDraw OnlineCells
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

abbrev Bank (D : Type) [Fintype D] :=
  ∀ n : Fin (Fintype.card D), Fin (n.val + 1)
abbrev Slot (R D : Type) [Fintype D] := R × Bank D
abbrev World (I R D U : Type) [Fintype D] := Tape I (Slot R D) U

variable {I R D U : Type} [Fintype D]

def index (Z : Finset D) (hz : 0 < Z.card) : Fin (Fintype.card D) :=
  ⟨Z.card - 1, by have := card_le_univ Z; omega⟩

def enumRow (Z : Finset D) (hz : 0 < Z.card) :
    Fin ((index Z hz).val + 1) ≃ ↥Z :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_coe,Fintype.card_fin]
    exact Nat.sub_add_cancel hz)

def pick (Z : Finset D) (hz : 0 < Z.card) (b : Bank D) : D :=
  (enumRow Z hz (b (index Z hz))).val

theorem pick_mem (Z : Finset D) (hz : 0 < Z.card) (b : Bank D) :
    pick Z hz b ∈ Z := (enumRow Z hz (b (index Z hz))).property

def peelBank (Z : Finset D) (hz : 0 < Z.card) :
    Bank D ≃ ↥Z × (∀ n : {n // n ≠ index Z hz}, Fin (n.val.val + 1)) :=
  (Equiv.piSplitAt (index Z hz) (fun j => Fin (j.val + 1))).trans
    (Equiv.prodCongr (enumRow Z hz) (Equiv.refl _))

variable [Fintype R] [Zero R] {s : Finset (World I R D U)} {i : I}
  {used : Finset (R × D)} {ban : Finset D} {n : ℕ}

def start (R D : Type) [Zero R] [Fintype D] : Slot R D := (0,fun _ => 0)

def rate (h : Free s i) : Roll s (univ : Finset R) where
  Tail := Bank D × ↥(child s (readAt i) (start R D))
  fin := inferInstance
  e := ((peel h (start R D)).trans (Equiv.prodAssoc _ _ _)).trans
    (Equiv.prodCongr (whole R) (Equiv.refl _))
  u w := (w.1 i).1
  read _ := rfl

def capacity (h : Free s i) (r : R) (Z : Finset D) (hz : 0 < Z.card) :
    Roll (child s (rate h).u r) Z where
  Tail := (∀ j : {j // j ≠ index Z hz}, Fin (j.val.val + 1)) ×
    ↥(child s (readAt i) (start R D))
  fin := inferInstance
  e := ((fiber (rate h) (mem_univ r)).trans
    (Equiv.prodCongr (peelBank Z hz) (Equiv.refl _))).trans (Equiv.prodAssoc _ _ _)
  u w := pick Z hz (w.1 i).2
  read _ := rfl

def rows (v : Valid used ban n) (h : Free s i) : Rows s used ban where
  rate := rate h
  cap r := capacity h r _ (row_bounds v r).1

def output (v : Valid used ban n) (a : Slot R D) : R × D :=
  (a.1,pick _ (row_bounds v a.1).1 a.2)

theorem result (v : Valid used ban n) (h : Free s i) (w : World I R D U) :
    answer (rows v h) w = output v (w.1 i) := rfl

omit [Zero R] in
theorem allowed_output (v : Valid used ban n) (a : Slot R D) :
    (output v a).2 ∉ ban ∧ output v a ∉ used :=
  (mem_allowed _ _ _).mp (pick_mem _ (row_bounds v a.1).1 a.2)

theorem conditional (v : Valid used ban n) (h : Free s i) (r : R) (d : D) :
    ((child (child s (fun w => (w.1 i).1) r)
      (fun w => pick _ (row_bounds v r).1 (w.1 i).2) d).card : ℚ) =
    (child s (fun w => (w.1 i).1) r).card *
      (if d ∈ allowed used ban r then 1 / ((allowed used ban r).card : ℚ) else 0) :=
  uniform (capacity h r _ (row_bounds v r).1) d

end CST2.StreamDraw
#print axioms CST2.StreamDraw.pick_mem
#print axioms CST2.StreamDraw.result
#print axioms CST2.StreamDraw.allowed_output
#print axioms CST2.StreamDraw.conditional
