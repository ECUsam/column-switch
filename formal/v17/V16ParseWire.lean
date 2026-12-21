import V16ParseHead
import DualDocket

/-! Typed message interface. No masks, polynomials, witness tests,
terminal draws or old linear maps are arguments of the parser. -/
open Finset Polynomial
open scoped Classical
noncomputable section
namespace CST2.V16Parse
open HonestRun ReverseFold ReverseThree ReverseBatch DualTurn
set_option maxHeartbeats 6000000
set_option maxRecDepth 22000
set_option genSizeOf false
set_option genInjectivity false

open Tensor DualJournal DualRegister DualDocket

variable {K : Type} [Field K] {N i k m : ℕ}

def permute (K : Type) [Field K] (e : Fin m ≃ Word Bool k) :
    (Fin m → K) ≃ₗ[K] Vec K k where
  toFun x w := x (e.symm w)
  invFun x i := x (e i)
  left_inv x := funext fun i => congrArg x (e.symm_apply_apply i)
  right_inv x := funext fun i => congrArg x (e.apply_symm_apply i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def directions (K : Type) [Field K] (e : Fin m ≃ Word Bool (k+3)) : Directions K k m :=
  let dual := (Pi.basisFun K (Word Bool (k+2))).constr K (M' := K)
  ((permute K e).trans (halves K (k+2))).trans (dual.prodCongr dual)

structure SwitchMsg (K : Type) (i : ℕ) where
  seed : Fin 34 → K
  scalar : K
  extra : Fin i → K
  announced : K
  points : Fin 3 → K
  packet : DualTurn.Packet K

def round (b : SwitchMsg K i) (draw : Fin (28+i) → Fin N) (ν : K)
    (y : Fin (28+i) → K) : Round K N i :=
  let p := b.packet
  let v := ν + ∑ l, BatchWire.weight (slots i) (shifts b.seed) (b.scalar,b.extra) l * y l
  let u := update v (p.first 0) (p.first 1) b.announced (p.first 2) (b.points 0)
  let r := update u (p.second 0) (p.second 1) 0 0 (b.points 1)
  ⟨b.seed,draw,b.scalar,b.extra,b.announced,
    (fun l => if l = 0 then decoded v (p.first 0) (p.first 1) b.announced (p.first 2)
      else if l = 1 then decoded u (p.second 0) (p.second 1) 0 0
      else decoded r (p.third 0) (p.third 1) 0 0), b.points⟩

theorem packets {Y : Type} {n : ℕ} {a : State K Y N} (w : Wiring a k)
    (d : Directions K k m) (D : Code K n k) (s : Source K n)
    (b : SwitchMsg K i) (draw : Fin (28+i) → Fin N) (y : Fin (28+i) → K) :
    (block w d D s (round b draw w.ν y)).packets y b.packet :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

structure HeadMsg (K : Type) where
  t : Word K 5
  s : K
  u : Word K 14
  A : Fin 4 → Word Bool 5 → K
  w : Head.Draw K (Fin 4) 5
  answer : K

structure EndMsg (K : Type) [Field K] where
  x : Vec K 8
  diff : Fin 8192 → Fin 7 → K
  η : Fin 32 → K
  t : Word K 8
  fs : List (HonestRun.Packet K)

structure Wire (F K : Type) [Field K] (t : ℕ) where
  ref : Commit K
  head : HeadMsg K
  first : SwitchMsg K 80
  second : SwitchMsg K 13
  ending : EndMsg K
  root1 : HybridTargets.State
  root2 : HybridTargets.State
  old : Fin 108 → Column F
  mid : Fin 41 → Octet K
  receipts : Fin 3 → DualWork.Ticket
  slot : ℕ → Fin t

structure Input {Spec F K : Type} [Field F] [Field K] [Fintype F] [Fintype K]
    {p : ℕ} (_c : Config Spec F K p) (t : ℕ) where
  d₁ : Code K 32768 11
  d₂ : Code K 8192 8
  coords₂ : Fin 2048 ≃ Word Bool 11
  h : Streams K
  entries : List (Wire F K t)
  extras : Fin t → List Prop

end CST2.V16Parse

