import Realized

/-! Public keys bind messages, not earlier random replies. A Kind stores
only how to parse the challenge *at* that key. An address may be queried
before any of the keys whose draws enter its arithmetic interpretation. -/
noncomputable section
open Finset Polynomial
open scoped Classical
namespace RationalSwitch.Wire.Deferred
open Compose
set_option maxHeartbeats 3400000
set_option maxRecDepth 7200
set_option exponentiation.threshold 2048
variable {B F K I O C Y : Type} [Field B] [Field K] {k l c : Bool}

inductive Kind (B K : Type) [Field B] [Field K] (k l c : Bool) (Y : Type) : Type 1
  | unused
  | anchor {Z : Type} [Fintype Z] (view : Y ≃ Pair K × Z)
  | projection {Z : Type} [Fintype Z] (view : Y ≃ Sample K × Z)
  | multiplier {Z : Type} [Fintype Z] (view : Y ≃ Z × Draws B c)
  | head {Z : Type} [Fintype Z] (view : Y ≃ Z × Test l × Weight K l)
  | tail {Z : Type} [Fintype Z] (view : Y ≃ Z × Back c)
  | link {Z : Type} [Fintype Z] (view : Y ≃ Z × Point k K)
  | first {Z : Type} [Fintype Z] (j : Fin 9) (view : Y ≃ Z × K)
  | last {Z : Type} [Fintype Z] (j : Fin 5) (view : Y ≃ Z × K)

def number : Stage → ℕ
  | .anchor => 0
  | .projection => 1
  | .multiplier => 2
  | .head => 3
  | .first j => 4+j.val
  | .link => 13
  | .tail => 14
  | .last j => 15+j.val

variable (s p : Sheet B F K l c)

def Kind.tag : Kind B K k l c Y → Option Stage
  | .unused => none
  | @Kind.anchor _ _ _ _ _ _ _ _ _ _ _ => some .anchor
  | @Kind.projection _ _ _ _ _ _ _ _ _ _ _ => some .projection
  | @Kind.multiplier _ _ _ _ _ _ _ _ _ _ _ => some .multiplier
  | @Kind.head _ _ _ _ _ _ _ _ _ _ _ => some .head
  | @Kind.tail _ _ _ _ _ _ _ _ _ _ _ => some .tail
  | @Kind.link _ _ _ _ _ _ _ _ _ _ _ => some .link
  | @Kind.first _ _ _ _ _ _ _ _ _ _ j _ => some (.first j)
  | @Kind.last _ _ _ _ _ _ _ _ _ _ j _ => some (.last j)

def Kind.hit (y : Y) : Kind B K k l c Y → Prop
  | .unused => False
  | @Kind.anchor _ _ _ _ _ _ _ _ _ _ v => s.form.z = (v y).1
  | @Kind.projection _ _ _ _ _ _ _ _ _ _ v => s.sample = (v y).1
  | @Kind.multiplier _ _ _ _ _ _ _ _ _ _ v => s.first.coins = (v y).2
  | @Kind.head _ _ _ _ _ _ _ _ _ _ v => s.draw = (v y).2.1 ∧ s.η = (v y).2.2
  | @Kind.tail _ _ _ _ _ _ _ _ _ _ v => s.lateDraw = (v y).2
  | @Kind.link _ _ _ _ _ _ _ _ _ _ v => s.ζ = (v y).2.val
  | @Kind.first _ _ _ _ _ _ _ _ _ _ j v => (s.early j).z = (v y).2
  | @Kind.last _ _ _ _ _ _ _ _ _ _ j v => (s.late j).z = (v y).2

def Kind.attach : Kind B K k l c Y → Frame B F K k l c Y
  | .unused => .unused
  | @Kind.anchor _ _ _ _ _ _ _ _ _ _ v => .anchor v p.page
  | @Kind.projection _ _ _ _ _ _ _ _ _ _ v => .projection v p.page p.form
  | @Kind.multiplier _ _ _ _ _ _ _ _ _ _ v => .multiplier v p.first.page
  | @Kind.head _ _ _ _ _ _ _ _ _ _ v => .head v p
  | @Kind.tail _ _ _ _ _ _ _ _ _ _ v => .tail v p
  | @Kind.link _ _ _ _ _ _ _ _ _ _ v => .link v p
  | @Kind.first _ _ _ _ _ _ _ _ _ _ j v => .first j v p
  | @Kind.last _ _ _ _ _ _ _ _ _ _ j v => .last j v p

def sameDraw : Stage → Prop
  | .anchor => s.form.z = p.form.z
  | .projection => s.sample = p.sample
  | .multiplier => s.first.coins = p.first.coins
  | .head => s.draw = p.draw ∧ s.η = p.η
  | .tail => s.lateDraw = p.lateDraw
  | .link => s.ζ = p.ζ
  | .first j => (s.early j).z = (p.early j).z
  | .last j => (s.late j).z = (p.late j).z

theorem same_draw (u : Kind B K k l c Y) (y : Y) (st : Stage)
    (tag : u.tag = some st) (hs : Kind.hit s y u) (hp : Kind.hit p y u) : sameDraw s p st := by
  cases u <;> simp only [Kind.tag, Option.some.injEq, reduceCtorEq] at tag
  all_goals subst st; simp only [sameDraw, Kind.hit] at hs hp ⊢
  all_goals first | exact hs.trans hp.symm | exact ⟨hs.1.trans hp.1.symm,hs.2.trans hp.2.symm⟩

/-- Only values determined before the current label is delivered.
'page' is the snapshot, not a complete encoded word. -/
def printed (s : Sheet B F K l c) (st : Stage) :=
  let h := number st
  (s.page,
   if 1 ≤ h then some (s.form.s,s.form.t,s.form.u,s.form.rows,s.form.value) else none,
   if 2 ≤ h then some s.first.page else none,
   if 3 ≤ h then some s.first.reply else none,
   fun j : Fin 9 => if 4+j.val ≤ h then some ((s.early j).a,(s.early j).b) else none,
   if 13 ≤ h then some s.h else none,
   if 14 ≤ h then some s.g else none,
   fun j : Fin 5 => if 15+j.val ≤ h then some ((s.late j).a,(s.late j).b) else none)

end RationalSwitch.Wire.Deferred
