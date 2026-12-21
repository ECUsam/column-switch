import DualJournal
import DualPackBear
import HybridDKTHead
import DualTurn

/-! Canonical head data from a frozen registration. The root and both
scalar values identify a statement. Coordinates and the decoder are fixed
for the experiment. Repeated openings at the same commitment have exactly
the same witness predicate, including on a partially visible head. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.DualRegister
open Tensor DualJournal HybridTargets DualHead CST2.Bind Coordinates
set_option maxHeartbeats 4200000
set_option maxRecDepth 11000

abbrev Column (F : Type) := Word Bool 5 → F
abbrev Octet (K : Type) := Fin 8 → K

structure Commit (K : Type) where
  root : State
  scalars : K × K

structure Config (Spec F K : Type) [Field F] [Field K] [Fintype F] [Fintype K]
    (p : ℕ) where
  prime : p = 2013265921 ∨ p = 2130706433
  size : Fintype.card F = p^2
  extension : Fintype.card K = p^6
  symbol : F
  square : symbol^2 = (DualPackDomain.nr p : F)
  coords : Fin 16384 ≃ Word Bool 14
  head : DualRows.Format Spec (Column F) 65536
  middle : DualRows.Format Spec (Octet K) 32768
  last : DualRows.Format Spec (Octet K) 8192
  codec : State ↪ HybridRawWire.Digest

structure Streams (K : Type) where
  anchor : State → MotherAnchor.Pair K 5 14
  challenge : FramedKey.Key → HybridRawWire.Digest
  old0 : FramedKey.Key → Fin 108 → Fin 65536
  old1 : FramedKey.Key → Fin 41 → Fin 32768
  old2 : FramedKey.Key → Fin 32 → Fin 8192

variable {F K Spec : Type} [Field F] [Field K] [Fintype F] [Fintype K]
  {p : ℕ} (c : Config Spec F K p) (j : Journal Spec)
  (h : Streams K) (u : Commit K)

def first := {c.head with root := u.root}
abbrev Visible := {i : Fin 65536 // (j.row (first c u) i).isSome}
def addr : Visible c j u ↪ Fin 65536 := ⟨Subtype.val,Subtype.val_injective⟩
def columns (i : Visible c j u) : Column F := (j.row (first c u) i.1).get i.2

variable [Algebra F K] [CharP F p]

def parent : Root F K (Visible c j u) 5 14 :=
  DualPackBear.root c.prime c.size c.symbol c.square
    (HybridDKT.matrix F c.prime c.coords (addr c j u)) (columns c j u)
    30920 (h.anchor u.root) u.scalars

abbrev Response := Opening (parent c j h u)
abbrev Port (o : Response c j h u) := o.state (addr c j u)

def contract (o : Response c j h u) (y : Column F) :=
  observer F K (Word Bool 5) o.w.1 y

include c in
omit [Algebra F K] [CharP F p] in
theorem enough : 162578044189 < Fintype.card F := by
  rw [c.size]
  rcases c.prime with rfl | rfl <;> decide +kernel

theorem first_row (o : Response c j h u)
    (s : DualTurn.Switches (Port c j h u o))
    (zero : s.first.flat (0,0) = 0) {i : Fin 65536} {y : Column F}
    (read : j.row (first c u) i = some y) :
    i ∈ (Port c j h u o).present ∧ s.first.leaf i = contract c j h u o y := by
  let z : Visible c j u := ⟨i,by rw [read]; rfl⟩
  have a : addr c j u z = i := rfl
  have val : columns c j u z = y :=
    Option.some.inj ((Option.some_get z.2).trans read)
  refine ⟨mem_map.mpr ⟨z,mem_univ _,a⟩,?_⟩
  have hr := s.first.zero_residual (addr c j u z)
  rw [zero] at hr
  have hv := FinishHead.residual (parent c j h u).D (columns c j u)
    o.q₀ o.q o.w (addr c j u) 0 z
  rw [val,LinearMap.zero_apply,zero_sub] at hv
  exact neg_inj.mp (hr.symm.trans hv)

end CST2.DualRegister
