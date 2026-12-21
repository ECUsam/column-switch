import V16ParseWire

/-! Construct all three tables against one journal. Draws are evaluated
on the post-receipt keys. The wire specifies neither the journal nor
the frozen contents of any column. -/
open Finset Polynomial
open scoped Classical
noncomputable section
namespace CST2.V16Parse
open HonestRun ReverseFold ReverseThree ReverseBatch DualTurn
set_option maxHeartbeats 6000000
set_option maxRecDepth 22000
set_option genSizeOf false
set_option genInjectivity false

open DualRegister DualJournal DualPacket DualDocket

variable {Spec F K : Type} [Field F] [Field K] [Fintype F] [Fintype K]
    [Algebra F K] {p t : ℕ} [CharP F p] {c : Config Spec F K p}
    (j : Journal Spec) (x : Input c t) (u : Wire F K t)

def reply : Response c j x.h u.ref :=
  ⟨u.head.t,u.head.s,u.head.u,u.head.A,u.head.w,u.head.answer⟩

def w₁ := headWiring (reply j x u) (addr c j u.ref)
def d₁ := directions K (k := 11) c.coords
def s₁ : Source K 32768 := j.row {c.middle with root := u.root1}
def b₁ := round u.first (x.h.old0 (u.receipts 0).key) (w₁ j x u).ν
  (DualRegister.contract c j x.h u.ref (reply j x u) ∘ u.old)

def turn₁ := block (w₁ j x u) (d₁ (c := c)) x.d₁ (s₁ (c := c) j u) (b₁ j x u)

def w₂ := tailWiring (k := 8) (turn₁ j x u).j
def d₂ := directions K (k := 8) x.coords₂
def s₂ : Source K 8192 := j.row {c.last with root := u.root2}
def b₂ := round u.second (x.h.old1 (u.receipts 1).key) (w₂ j x u).ν
  (HonestBatch.dot (HonestRows.weights order (DualEndPort.draws (turn₁ j x u))) ∘ u.mid)

def turn₂ := block (w₂ j x u) (d₂ x) x.d₂ (s₂ (c := c) j u) (b₂ j x u)

def switches : Switches (Port c j x.h u.ref (reply j x u)) where
  first := turn₁ j x u
  second := turn₂ j x u
  secondZero := map_zero (halves K 10).symm

def item : Item c j x.h u.ref where
  reply := reply j x u
  turns := switches j x u
  ending := ⟨u.ending.x, x.h.old2 (u.receipts 2).key,
    u.ending.diff, u.ending.η, u.ending.t, u.ending.fs⟩
  firstMsg := u.first.packet
  secondMsg := u.second.packet
  root1 := u.root1
  root2 := u.root2
  old := u.old
  mid := u.mid
  receipts := u.receipts

theorem loaded : Loaded (item j x u) where
  atZero := headZero (F := F) (K := K) (k := 11)
  mid := lookup (w₁ j x u) (d₁ (c := c)) x.d₁ (s₁ (c := c) j u) (b₁ j x u)
  tail := lookup (w₂ j x u) (d₂ x) x.d₂ (s₂ (c := c) j u) (b₂ j x u)

theorem endpoint_packets :
    (item j x u).turns.packets (item j x u).headValues (item j x u).midValues
      u.first.packet u.second.packet :=
  ⟨packets (w₁ j x u) (d₁ (c := c)) x.d₁ (s₁ (c := c) j u) u.first
     (x.h.old0 (u.receipts 0).key) (item j x u).headValues,
   packets (w₂ j x u) (d₂ x) x.d₂ (s₂ (c := c) j u) u.second
     (x.h.old1 (u.receipts 1).key) (item j x u).midValues⟩

theorem receipt_draws : (item j x u).draws (fun i => (u.receipts i).key) :=
  ⟨rfl,rfl,rfl⟩

theorem scalar_setup : (item j x u).turns.setup ↔
    RankFilter.Dist x.d₁ 2283 ∧ RankFilter.Dist x.d₂ 293 := Iff.rfl

end CST2.V16Parse

