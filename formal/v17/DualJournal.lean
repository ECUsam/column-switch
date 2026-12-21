import DualRowsTail
import DualWork

/-! Observable log data. Both acceptance and the inverse work lookup
are defined on this record. The record contains no gate flags and no
proof about which events took place. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.DualJournal
open HybridExperiment HybridRawWire HybridTargets DualWork FramedKey
set_option maxRecDepth 8000
set_option maxHeartbeats 3500000

structure Journal (Spec : Type) where
  iv : State
  queries : List Query
  count : ℕ
  log : HybridFreeze.Log Spec Block State count

variable {Spec E : Type} {n m : ℕ} (j : Journal Spec)

def Journal.row (d : DualRows.Format Spec E n) (i : Fin n) :=
  (HybridFreezePath.frozen j.log d.blocks d.tree d.root (d.route i)).bind (d.decode i)

def Journal.proved (d : DualRows.Format Spec E n) (draw : Fin m → Fin n)
    (vals : Fin m → E) : Prop :=
  ∀ i, ∃ bs, HybridFreezePath.Auth j.log d.blocks d.tree d.root (d.route (draw i)) bs ∧
    d.decode (draw i) bs = some (vals i)

def Journal.finalAt (u : Work) : Query := (j.log.compress (j.iv,start u), endBlock)

def Journal.work (b : Bundle) : Prop :=
  ∀ i, let k := b.ticket i
       (∃ xs f, k.before = xs ++ [f] ∧ f.tag = (if i.val = 2 then 8 else 24)) ∧
       k.input.1 = b.challenge (.opening,k.before) ∧
       (j.iv,start k.input) ∈ j.queries ∧ j.finalAt k.input ∈ j.queries ∧
       b.codec (j.log.compress (j.finalAt k.input)) = k.digest ∧
       low k.digest < threshold i

def Journal.order (b : Bundle) : Prop :=
  ∀ i, arrival j.queries (j.iv,start (b.ticket i).input) <
       arrival j.queries (j.finalAt (b.ticket i).input)

def Journal.keyAt (b : Bundle) (i : Fin 3) : Option Key :=
  let y := j.finalAt (b.ticket i).input
  let test := fun u => (j.iv,start u) ∈ j.queries ∧
    arrival j.queries (j.iv,start u) < arrival j.queries y ∧ j.finalAt u = y
  (findInput test j.queries).map fun u =>
    post (b.ticket i).before u (b.codec (j.log.compress y))

variable {Ω X : Type} [Fintype Ω] {p t : ℕ}
    {g : Gates Ω p t .hybrid} (v : View Spec X g) (w : Ω)

def capture : Journal Spec := ⟨v.iv,v.queries w,v.m w,v.logs w⟩

theorem work_keys (hr : Receipts v w) (b : Bundle)
    (ha : (capture v w).work b) (ho : (capture v w).order b) :
    ∀ i, (capture v w).keyAt b i = some (b.ticket i).key :=
  b.keys v w (b.restore v w hr ⟨ha,ho⟩)

theorem work_ordered (hr : HybridTargetsFrame.Ready v.iv (v.logs w)) (b : Bundle)
    (ha : (capture v w).work b) : (capture v w).order b :=
  (b.ordered v w hr ha).2

theorem observed (hs : Snapshot v w) (d : DualRows.Format Spec E n)
    {draw : Fin m → Fin n} {vals : Fin m → E}
    (a : (capture v w).proved d draw vals) :
    ∀ r, (capture v w).row d (draw r) = some (vals r) :=
  fun r => DualRows.recover v w d hs (a r)

theorem sampled (hs : Snapshot v w) (d : DualRows.Format Spec E n)
    {draw : Fin m → Fin n} {vals : Fin m → E}
    (present : Finset (Fin n)) (col : Fin n → E)
    (ha : ∀ i, (capture v w).row d i = if i ∈ present then some (col i) else none)
    (a : (capture v w).proved d draw vals) :
    ∀ i, draw i ∈ present ∧ col (draw i) = vals i :=
  DualRows.sampled v w d hs ha a

end CST2.DualJournal
