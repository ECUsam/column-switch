import V16ParseSplit

/-! Construct the block from the scalar generator, the old affine state,
and the frozen octets. Missing columns have a deterministic zero fill,
independent of the authenticated openings. -/
open Finset Polynomial
open scoped Classical
noncomputable section
namespace CST2.V16Parse
open HonestRun ReverseFold ReverseThree ReverseBatch DualTurn
set_option maxHeartbeats 6000000
set_option maxRecDepth 22000
set_option genSizeOf false
set_option genInjectivity false

variable {E Y : Type} [Field E] {N n i k m : ℕ}

structure Wiring (a : State E Y N) (k : ℕ) where
  flat : Twins E (k+2) ≃ Y
  form : Twins E (k+2) →ₗ[E] E
  row : Fin N → Twins E (k+2) →ₗ[E] E
  ν : E
  leaf : Fin N → E
  delta : ∀ x, a.delta (flat x) = form x - ν
  residual : ∀ x l, a.residual (flat x) l = row l x - leaf l

def tailWiring (s : Step E (Fin n) (Vec E (k+3)) E) :
    Wiring (SwitchPort.port s) k where
  flat := (halves E (k+2)).symm.toEquiv
  form := (nextWeight s).comp (halves E (k+2)).symm.toLinearMap
  row i := (s.D i).comp (halves E (k+2)).symm.toLinearMap
  ν := s.q.eval s.t
  leaf i := (1-s.t) • s.f i + s.t • s.g i
  delta _ := rfl
  residual _ _ := rfl

structure Round (E : Type) [Field E] (N i : ℕ) where
  seed : Fin 34 → E
  draw : Fin (28+i) → Fin N
  scalar : E
  extra : Fin i → E
  announced : E
  q : Fin 3 → E[X]
  t : Fin 3 → E

abbrev Directions (E : Type) [Field E] (k m : ℕ) :=
  (Fin m → E) ≃ₗ[E] ReplyModel.Pair E (Vec E (k+2))

abbrev Code (E : Type) [Field E] (n k : ℕ) := Fin n → Vec E k →ₗ[E] E

abbrev Source (E : Type) (n : ℕ) := Fin n → Option (Fin 8 → E)

def present (r : Source E n) := univ.filter fun l => (r l).isSome

def lower (y : Fin 8 → E) := ((y 0,y 1),(y 2,y 3))
def upper (y : Fin 8 → E) := ((y 4,y 5),(y 6,y 7))

def readBack (y : Fin 8 → E) (z : Tensor.Word Bool 3) :=
  let u : Bool × Bool × Bool × Unit := z
  DualEndPort.bit u.2.2.1 (DualEndPort.bit u.2.1 (DualEndPort.bit u.1 (lower y,upper y)))

omit [Field E] in
theorem readBack_pack (y : Fin 8 → E) (z : Tensor.Word Bool 3) :
    readBack y z = y (pack z) := by
  change Bool × Bool × Bool × Unit at z
  obtain ⟨a,b,c,⟨⟩⟩ := z
  cases a <;> cases b <;> cases c <;> rfl

variable {a : State E Y N} (w : Wiring a k) (d : Directions E k m)
    (D : Code E n k) (r : Source E n) (b : Round E N i)

def start : Step E (Fin n) (Vec E (k+2)) ((E × E) × (E × E)) where
  D := up (up D)
  mask := present r
  f l := lower ((r l).getD 0)
  g l := upper ((r l).getD 0)
  a := BatchWire.bump (fstWeight w.form) (fun l => fstWeight (w.row l)) b.draw
    (BatchWire.weight (slots i) (shifts b.seed) (b.scalar,b.extra))
  b := BatchWire.bump (sndWeight w.form) (fun l => sndWeight (w.row l)) b.draw
    (BatchWire.weight (slots i) (shifts b.seed) (b.scalar,b.extra))
  h := (d (Eliminate.H m b.seed)).1
  k := (d (Eliminate.H m b.seed)).2
  q := b.q 0
  t := b.t 0

def block : Block a n i k m where
  seed := b.seed
  draw := b.draw
  scalar := b.scalar
  extra := b.extra
  announced := b.announced
  f := start w d D r b
  g := down (start w d D r b) (up D) (b.q 1) (b.t 1)
  j := down (down (start w d D r b) (up D) (b.q 1) (b.t 1)) D (b.q 2) (b.t 2)
  fg := connect _ _ _ _ rfl
  gj := connect _ _ _ _ rfl
  flat := w.flat
  directions := d
  direction := rfl
  left := fstWeight w.form
  right := sndWeight w.form
  A l := fstWeight (w.row l)
  B l := sndWeight (w.row l)
  ν := w.ν
  leaf := w.leaf
  delta x := by rw [w.delta, split_weight w.form x]
  residual x l := by rw [w.residual, split_weight (w.row l) x]
  weightA := rfl
  weightB := rfl

theorem octets (l : Fin n) :
    (fun e => DualEndPort.entries (block w d D r b) l (order e)) = (r l).getD 0 := by
  funext e
  change readBack ((r l).getD 0) (unpack e) = _
  rw [readBack_pack, pack_unpack]

theorem lookup (l : Fin n) :
    r l = if l ∈ (block w d D r b).port.present then
      some (fun e => DualEndPort.entries (block w d D r b) l (order e)) else none := by
  rw [octets]
  change r l = if l ∈ present r then some ((r l).getD 0) else none
  cases h : r l <;> simp [present,h]

end CST2.V16Parse

