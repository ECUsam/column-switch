import SetupExposure
import PairRows

/-! The three actual public matrices. A setup exception is an excess
of zeros or score on the generated rows themselves. The probability
fields of SetupUnion.Events are constructed by the exposure argument. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.TensorSetup
open DenseRows SetupExposure WorkNumbers CodeProject
set_option maxHeartbeats 4200000
set_option maxRecDepth 7200

variable {Ω F : Type} [Fintype Ω] [Field F] [Fintype F]

structure Matrices (Ω F : Type) where
  head : Ω → Fin 65536 → Fin 16384 → F
  mid : Ω → Fin 32768 → Fin 2048 → F
  last : Ω → Fin 8192 → Fin 256 → F

def parameters (q b k n d τ : ℕ) : TensorCover.Table :=
  let r := k/b
  let N := d*r
  ⟨N, if b = 8 then 2 else d, q, b, n/r, if d = 1 then 1 else q+1,
    if d = 1 then 1 else 3, if b = 8 then 2 else 1,
    fun M => if d = 1 ∧ M = 1 then 1 else r, fun M => ((τ+1)*M+N-1)/N⟩

structure Single {k n : ℕ} (A : Ω → Fin n → Fin k → F) (Z D : ℕ) where
  scalar : Proof (parameters (Fintype.card F) 16 k n 1 Z) (fun w => ¬zeroCap (A w) Z)
  triple : Proof (parameters (Fintype.card F) 16 k n 2 D)
    (fun w => zeroCap (A w) Z ∧ ¬scoreCap (A w) D)

def excess {k n : ℕ} (A : Ω → Fin n → Fin k → F) (Z D : ℕ) (w : Ω) :=
  ¬(zeroCap (A w) Z ∧ scoreCap (A w) D)

theorem both {k n Z D : ℕ} {A : Ω → Fin n → Fin k → F} (h : Single A Z D) :
    ProductAverage.prob (excess A Z D) < 1/(2:ℚ)^164 := by
  rw [← measured]
  apply TensorCover.dense nz _ (fun w => ¬zeroCap (A w) Z)
    (fun w => zeroCap (A w) Z ∧ ¬scoreCap (A w) D)
  · intro w hw
    by_cases a : zeroCap (A w) Z
    · exact .inr ⟨a,fun b => hw ⟨a,b⟩⟩
    · exact .inl a
  · rw [measured]
    exact rate h.scalar
  · rw [measured]
    exact rate h.triple

variable (A : Matrices Ω F)

structure Dense where
  first : Single A.head 18432 39936
  second : Single A.mid 2432 5120
  third : Single A.last 304 640

abbrev Diag {k n : ℕ} (G : Ω → Fin n → Fin k → F) (Z : ℕ) :=
  Proof (parameters (Fintype.card F) 8 k n 1 Z) (fun w => ¬zeroCap (G w) Z)

structure Swift where
  first : Diag A.head 19456
  second : Diag A.mid 2432
  third : Diag A.last 304

def three (x y z : Ω → Prop) (i : Fin 3) := if i.val = 0 then x else if i.val = 1 then y else z

theorem three_le {x y z : Ω → Prop} {a : ℚ}
    (hx : ProductAverage.prob x < a) (hy : ProductAverage.prob y < a)
    (hz : ProductAverage.prob z < a) (i : Fin 3) :
    ProductAverage.prob (three x y z i) ≤ a := by
  unfold three
  split
  · exact hx.le
  · split
    · exact hy.le
    · exact hz.le

def denseEvents (p : ℕ) (h : Dense A) : SetupUnion.Events Ω (dense16 p) where
  first := three (excess A.head 18432 39936) (excess A.mid 2432 5120) (excess A.last 304 640)
  second := fun _ _ => False
  hf := three_le (both h.first) (both h.second) (both h.third)
  hs i := Fin.elim0 i

def swiftEvents (p : ℕ) (h : Swift A) : SetupUnion.Events Ω (swift p) where
  first := three (fun w => ¬zeroCap (A.head w) 19456)
    (fun w => ¬zeroCap (A.mid w) 2432) (fun w => ¬zeroCap (A.last w) 304)
  second := fun _ _ => False
  hf := three_le (rate h.first) (rate h.second) (rate h.third)
  hs i := Fin.elim0 i

theorem dense_lists {p : ℕ} {h : Dense A} {w : Ω} (hw : ¬SetupUnion.bad (denseEvents A p h) w) :
    scalarList (A.head w) 32318 2530 ∧ scalarList (A.mid w) 7800 2530 ∧
    scalarList (A.last w) 1362 2530 := by
  have first : ¬excess A.head 18432 39936 w := fun e => hw (.inl ⟨(0 : Fin 3),e⟩)
  have middle : ¬excess A.mid 2432 5120 w := fun e => hw (.inl ⟨(1 : Fin 3),e⟩)
  have last : ¬excess A.last 304 640 w := fun e => hw (.inl ⟨(2 : Fin 3),e⟩)
  obtain ⟨z,d⟩ := not_not.mp first
  obtain ⟨u,v⟩ := not_not.mp middle
  obtain ⟨x,y⟩ := not_not.mp last
  exact ⟨DenseRows.head _ z d,DenseRows.middle _ u v,DenseRows.last _ x y⟩

theorem swift_lists {p : ℕ} {h : Swift A} {w : Ω} (hw : ¬SetupUnion.bad (swiftEvents A p h) w) :
    scalarList (A.head w) 35714 2530 ∧ scalarList (A.mid w) 8932 2530 ∧
    scalarList (A.last w) 1580 2530 := by
  have a : zeroCap (A.head w) 19456 := by
    by_contra e
    exact hw (.inl ⟨(0 : Fin 3),e⟩)
  have b : zeroCap (A.mid w) 2432 := by
    by_contra e
    exact hw (.inl ⟨(1 : Fin 3),e⟩)
  have c : zeroCap (A.last w) 304 := by
    by_contra e
    exact hw (.inl ⟨(2 : Fin 3),e⟩)
  exact ⟨PairRows.swift_head _ a,PairRows.swift_middle _ b,PairRows.swift_last _ c⟩

end CST2.TensorSetup
#print axioms CST2.TensorSetup.both
#print axioms CST2.TensorSetup.three_le
#print axioms CST2.TensorSetup.dense_lists
#print axioms CST2.TensorSetup.swift_lists
