import DualPacket
import DualHeadArk

/-! Direct deterministic recovery on the three registered tables.
Authentication is checked on received rows. Membership and all three
contractions are derived on the frozen rows before any reverse solve. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.DualRecover
open DualRegister DualJournal DualPacket HybridExperiment
set_option maxRecDepth 24000
set_option maxHeartbeats 6500000

theorem unwrap {A B : Type} (x : A) (f : A → Option B) :
    (some x).bind f = f x := rfl

variable {Spec F K Ω X : Type} [Field F] [Field K] [Fintype F] [Fintype K]
  [Algebra F K] {p t : ℕ} [CharP F p]
  {c : Config Spec F K p} {h : Streams K} {u : Commit K}
  [Fintype Ω] {g : Gates Ω p t .hybrid} (v : View Spec X g) (w : Ω)
  (a : Item c (capture v w) h u)

theorem authenticated (hs : Snapshot v w) (hl : Loaded a) (ha : Checks a) :
    a.turns.accept ∧ DualEnd.accept a.final := by
  have firstRead := observed v w hs (first c u) ha.headAuth
  have middle := sampled v w hs a.midFormat a.turns.first.port.present a.turns.middle
    hl.mid ha.midAuth
  have last := sampled v w hs a.endFormat a.turns.port.present a.final.col
    hl.tail ha.endAuth
  exact ⟨a.turns.authenticated_wire (a.turns.packets_wire ha.endpoints)
    (fun i => first_row c (capture v w) h u a.reply a.turns hl.atZero (firstRead i))
    middle, DualEnd.authenticate a.final ha.close last⟩

theorem recover (hs : Snapshot v w) (hr : Receipts v w)
    (hl : Loaded a) (ha : Checks a) (ho : (capture v w).order a.work)
    (hd : a.turns.setup) (ok : ¬PathEvents.hit a.fees) :
    a.success := by
  have keys : a.reconstructed :=
    ⟨fun i => (a.receipts i).key, work_keys v w hr a.work ha.work ho,ha.draws⟩
  obtain ⟨turns,terminal⟩ := authenticated v w a hs hl ha
  have no := mt (faults a).mpr ok
  have last := DualEnd.recover a.final terminal (fun e => no (.inr (.inr e)))
  obtain ⟨x,hx,hv⟩ := a.turns.recover last hd turns (fun e => no (.inr (.inl e)))
  have listCap : ListBound F (parent c (capture v w) h u).D 30920 162578044189 :=
    DualHeadArk.limit c.prime c.coords (addr c (capture v w) u)
  have result := a.reply.correct (addr c (capture v w) u) listCap (enough c) ha.head
    (m:=2^40) (fun e => no (.inl e)) x hv
  have raw := DualPackRaw.extracted (parent c (capture v w) h u) c.size c.symbol
    rfl a.reply _ result
  have output : a.extract = a.reply.run x := by
    rw [Item.extract, ite_eq_left keys, Item.reverse, hx, unwrap]
  unfold Item.success
  rw [output]
  unfold Item.read
  exact raw

theorem ready (hlog : HybridTargetsFrame.Ready v.iv (v.logs w))
    (hl : Loaded a) (ha : Checks a) (hd : a.turns.setup)
    (ok : ¬PathEvents.hit a.fees) : a.success := by
  obtain ⟨hs,hr⟩ := HybridExperiment.replay v w hlog
  exact recover v w a hs hr hl ha (work_ordered v w hlog a.work ha.work) hd ok

end CST2.DualRecover
