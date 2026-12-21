import DualRegister
import DualTurnContraction
import DualHeadHistory
import DualTurnPacket

/-! The reverse pass has fixed dimensions. Only the first leaf of an
address is authenticated in the log. The batches still use the full
lists of draws, including repeated positions. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.DualPacket
open DualRegister DualJournal HybridTargets DualWork Tensor
open CST2.Bind (MatrixMap)
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

variable {Spec F K : Type} [Field F] [Field K] [Fintype F] [Fintype K]
  [Algebra F K] {p : ℕ} [CharP F p]

set_option genSizeOf false
set_option genInjectivity false
structure Body {N : Type} [Fintype N] (r : DualHead.Root F K N 5 14) (ad : N ↪ Fin 65536) where
  reply : DualHead.Opening r
  turns : DualTurn.Switches (reply.state ad)
  ending : DualEndPort.Message K
  firstMsg : DualTurn.Packet K
  secondMsg : DualTurn.Packet K
  root1 : State
  root2 : State
  old : Fin 108 → Column F
  mid : Fin 41 → Octet K
  receipts : Fin 3 → Ticket

abbrev Item (c : Config Spec F K p) (j : Journal Spec) (h : Streams K) (u : Commit K) :=
  Body (parent c j h u) (addr c j u)

variable {c : Config Spec F K p} {j : Journal Spec} {h : Streams K} {u : Commit K}
  (a : Item c j h u)

def Item.final := DualEndPort.build a.turns.second DualTurn.order a.ending
def Item.work : Bundle := ⟨c.codec,h.challenge,a.receipts⟩
def Item.midFormat := {c.middle with root := a.root1}
def Item.endFormat := {c.last with root := a.root2}
def Item.headValues := DualRegister.contract c j h u a.reply ∘ a.old
def Item.midValues := a.turns.contract ∘ a.mid

/-- This is an equality of parsed data at all addresses. It contains
no sampling, acceptance or successful recovery requirement. -/
structure Loaded : Prop where
  atZero : a.turns.first.flat (0,0) = 0
  mid : ∀ i, j.row a.midFormat i =
    if i ∈ a.turns.first.port.present then some (a.turns.middle i) else none
  tail : ∀ i, j.row a.endFormat i =
    if i ∈ a.turns.port.present then some (a.final.col i) else none

def Item.draws (k : Fin 3 → FramedKey.Key) : Prop :=
  h.old0 (k 0) = a.turns.first.draw ∧ h.old1 (k 1) = a.turns.second.draw ∧
  h.old2 (k 2) = a.final.d

/-- Public tests on the received claims, endpoints, receipts and paths. -/
structure Checks : Prop where
  head : a.reply.accept
  endpoints : a.turns.packets a.headValues a.midValues a.firstMsg a.secondMsg
  close : DualEnd.arithmetic a.final
  work : j.work a.work
  draws : a.draws (fun i => (a.receipts i).key)
  headAuth : j.proved (first c u) a.turns.first.draw a.old
  midAuth : j.proved a.midFormat a.turns.second.draw a.mid
  endAuth : j.proved a.endFormat a.final.d (DualEnd.leaf a.final ∘ a.final.d)

/-- Resolve post-receipt keys from the chronological log, including
the check that the same streams determine all three lists. -/
def Item.reconstructed : Prop :=
  ∃ k, (∀ i, j.keyAt a.work i = some (k i)) ∧ a.draws k

def Item.reverse : Option (MatrixMap F 5 14) :=
  ((a.turns.second.recover a.final.x).bind a.turns.first.recover).bind a.reply.run

def Item.extract : Option (MatrixMap F 5 14) :=
  if a.reconstructed then a.reverse else none

def Item.read (X : MatrixMap F 5 14) :=
  DualPackRaw.evaluate F K (DualPackRaw.message (parent c j h u) c.size c.symbol rfl X)
    (HeadValue.suffix a.reply.s 5 a.reply.t, a.reply.u)

def Item.success :=
  ReverseChain.correct (parent c j h u).W a.read a.reply.answer a.extract

def Item.fees : List Prop :=
  DualHeadHistory.firstFail (parent c j h u) ::
    DualHeadHistory.secondFail a.reply :: (a.turns.events ++ DualEnd.events a.final)

theorem count (ha : Checks a) : a.fees.length = 23 := by
  rw [Item.fees,List.length_cons,List.length_cons,List.length_append,
    a.turns.count,DualEnd.nine a.final ha.close]

theorem faults : PathEvents.hit a.fees ↔
    a.reply.bad (2^40) ∨ PathEvents.hit a.turns.events ∨ DualEnd.bad a.final := by
  have join (x y : List Prop) : PathEvents.hit (x ++ y) ↔
      PathEvents.hit x ∨ PathEvents.hit y := by
    simp only [PathEvents.hit,List.mem_append,or_and_right,exists_or]
  rw [Item.fees,PathEvents.cons,PathEvents.cons,join,DualEnd.all,← or_assoc,
    DualHeadHistory.split]

theorem repeated (b : Item c j h u) (ha : a.success) (hb : b.success) :
    a.extract = b.extract ∧ ∃ X, (parent c j h u).W X ∧
      a.read X = a.reply.answer ∧ b.read X = b.reply.answer :=
  ReverseChain.common ha hb

end CST2.DualPacket
