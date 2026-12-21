import GateTiming
import AdaptiveExtraction

/-! Recover the local ledger from first reads of the gate, work and
tag-9 domains. A failure at a post key requires a valid receipt. The
unpaid cases reduce to a single test on the current coordinate and
when necessary one separate unopened 256-bit coordinate. -/
open Finset Function
open scoped Classical
noncomputable section
namespace CST2.GateLocal
open GateReceipt GateOrder GatePath FreshOrder GateTiming WorkNumbers FreshLedger
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
variable {J P S : Type} [DecidableEq J] {Y : J → Type} [∀ i, Fintype (Y i)]
    {t : ℕ} {r : Profile} (M : Machine Y S) (s : S) (D : Codec P Y)
    (fail : Fin t → (∀ j, Y j) → Prop)

/-- Only a test at the current fresh stream key is required.
The test may depend on every coordinate except its own answer. -/
structure Cover (r : Profile) : Prop where
  rate : ∀ a, D.rate a ∈ etas r ∧ 0 ≤ (D.rate a).1
  active : ∀ i w, fail i w → stream (slot M s w D i.val)
  valid_post : ∀ i w a e, slot M s w D i.val = .post a e → fail i w →
    valid (book M s w D t) a e
  ordinary : ∀ i w k, fresh M s w i.val k → stream (D.decode k) →
    (∀ a e, D.decode k ≠ .post a e) → paid (fail i) (beta r) k w
  post : ∀ i w a e, slot M s w D i.val = .post a e →
    paid (fail i) (D.rate a).1 (D.post a e) w

variable {i : Fin t} {x : ∀ j, Y j} {a : P} {e : Receipt}

theorem active_key (h : Cover M s D fail r) (i : Fin t) (x : ∀ j, Y j)
    (hn : i ∉ (run M s D t x).keys) (w : ∀ j, Y j)
    (hy : (history M i.val s).r x w) (hf : fail i w) : False := by
  apply hn
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  change stream (slot M s x D i.val)
  rw [same M s x D hy]
  exact h.active i w hf

theorem accepted (h : Cover M s D fail r) (i : Fin t) (x : ∀ j, Y j)
    (hk : i ∈ (run M s D t x).known) :
    direct M s i.val x (fail i) ((run M s D t x).η ((run M s D t x).owner i)) := by
  obtain ⟨a,e,hi,_,hg,_⟩ := witnesses (book M s x D t) (mem_filter.mp hk).2
  have he : (run M s D t x).η ((run M s D t x).owner i) = (D.rate a).1 := by
    change (price (book M s x D t) (owner (book M s x D t) i)).1 = _
    rw [price,hg]
    rfl
  rw [he]
  exact ⟨D.post a e,((at_post M s x D _ a e).mp hi).2,
    fun w hw => h.post i w a e ((same M s x D hw).symm.trans hi)⟩

theorem guessed (h : Cover M s D fail r) (w : ∀ j, Y j)
    (hw : slot M s w D i.val = .post a e) :
    paid (fail i) (xi r) (D.post a e) w := by
  obtain ⟨f,hq,hs⟩ := h.post i w a e hw
  exact ⟨f,hq.trans (GateReceipt.below (List.mem_map_of_mem (f := Prod.fst) (h.rate a).1)),hs⟩

theorem unseen_gate (h : Cover M s D fail r)
    (hi : slot M s x D i.val = .post a e)
    (hg : D.gate a ∉ keys M x i.val s) :
    pending M s i.val x (fail i) (2^256) (xi r) := by
  have hn : D.gate a ≠ D.post a e := by
    intro he
    have g := (D.gate_iff (D.post a e) a).mpr he.symm
    rw [(D.post_iff _ a e).mpr rfl] at g
    contradiction
  refine ⟨D.gate a,D.post a e,hg,((at_post M s x D _ a e).mp hi).2,hn,
    D.rest a,D.pos a,D.challenge a,e.challenge,?_,?_⟩
  · exact fun w hy hf => (h.valid_post i w a e ((same M s x D hy).symm.trans hi) hf).1
  · exact fun w hy _ => guessed M s D fail h w ((same M s x D hy).symm.trans hi)

theorem unseen_work (h : Cover M s D fail r)
    (hi : slot M s x D i.val = .post a e)
    (hw : D.work e.challenge e.nonce ∉ keys M x i.val s) :
    pending M s i.val x (fail i) (2^256) (xi r) := by
  have hn : D.work e.challenge e.nonce ≠ D.post a e := by
    intro he
    have g := (D.work_iff (D.post a e) e.challenge e.nonce).mpr he.symm
    rw [(D.post_iff _ a e).mpr rfl] at g
    contradiction
  refine ⟨D.work e.challenge e.nonce,D.post a e,hw,((at_post M s x D _ a e).mp hi).2,hn,
    1,by decide,D.digest e.challenge e.nonce,e.digest,?_,?_⟩
  · exact fun w hy hf => (h.valid_post i w a e ((same M s x D hy).symm.trans hi) hf).2.1
  · exact fun w hy _ => guessed M s D fail h w ((same M s x D hy).symm.trans hi)

theorem invalid_receipt (hR : Recall M s D) (h : Cover M s D fail r)
    (hi : slot M s x D i.val = .post a e)
    (hg : D.gate a ∈ keys M x i.val s) (hw : D.work e.challenge e.nonce ∈ keys M x i.val s)
    (hn : i ∉ (run M s D t x).known)
    (w : ∀ j, Y j) (hy : (history M i.val s).r x w) (hf : fail i w) : False := by
  obtain ⟨hc,hd,hl⟩ := h.valid_post i w a e ((same M s x D hy).symm.trans hi) hf
  apply hn
  exact mem_filter.mpr ⟨mem_univ _,a,e,hi,
    ⟨(hR.gate _ x w hy a hg).trans hc,(hR.work _ x w hy _ _ hw).trans hd,hl⟩,
    (previous_gate M s x D i a).mpr hg,(previous_work M s x D i _ _).mpr hw⟩

theorem remaining (hr : r ∈ profiles) (hR : Recall M s D) (h : Cover M s D fail r)
    (i : Fin t) (x : ∀ j, Y j) (hk : i ∈ (run M s D t x).keys)
    (hn : i ∉ (run M s D t x).known) :
    direct M s i.val x (fail i) (beta r) ∨ pending M s i.val x (fail i) (2^256) (xi r) := by
  by_cases hp : ∃ a e, slot M s x D i.val = .post a e
  · obtain ⟨a,e,hi⟩ := hp
    by_cases hg : D.gate a ∈ keys M x i.val s
    · by_cases hw : D.work e.challenge e.nonce ∈ keys M x i.val s
      · have hj := ((at_post M s x D _ a e).mp hi).2
        left
        refine ⟨D.post a e,hj,?_⟩
        intro w hy
        refine ⟨⟨fun _ => False,0,by simp [ProductAverage.prob]⟩,
          (WorkNumbers.certificate hr).2.2.2.1,?_⟩
        exact fun b hb => invalid_receipt M s D fail hR h hi hg hw hn _
          ((GateOrder.absent M hj w b).mpr hy) hb
      · exact Or.inr (unseen_work M s D fail h hi hw)
    · exact Or.inr (unseen_gate M s D fail h hi hg)
  · left
    have ha : stream (slot M s x D i.val) := (mem_filter.mp hk).2
    have hf : ∃ k, fresh M s x i.val k := by
      by_contra hnone
      rw [slot,dite_eq_right hnone] at ha
      exact ha
    obtain ⟨k,hk⟩ := hf
    have he := current M s x D hk
    refine ⟨k,hk.2,?_⟩
    intro w hw
    have hfw : fresh M s w i.val k := by
      unfold fresh
      rw [← show state M x i.val s = state M w i.val s from congrArg Prod.snd hw,
        ← show keys M x i.val s = keys M w i.val s from congrArg Prod.fst hw]
      exact hk
    exact h.ordinary i w k hfw (he ▸ ha) (fun a e hq => hp ⟨a,e,he.trans hq⟩)

theorem assemble (hr : r ∈ profiles) (hR : Recall M s D) (h : Cover M s D fail r) :
    AdaptiveExtraction.Local M s (run M s D t) fail r where
  fees x := GateReceipt.fees (book M s x D t) r h.rate
  gates := gate_step M s D hR
  work := work_step M s D hR
  labels := labels M s D
  lows := lows M s D
  inactive := active_key M s D fail h
  known := accepted M s D fail h
  other := remaining M s D fail hr hR h

end CST2.GateLocal
#print axioms CST2.GateLocal.active_key
#print axioms CST2.GateLocal.accepted
#print axioms CST2.GateLocal.guessed
#print axioms CST2.GateLocal.unseen_gate
#print axioms CST2.GateLocal.unseen_work
#print axioms CST2.GateLocal.invalid_receipt
#print axioms CST2.GateLocal.remaining
#print axioms CST2.GateLocal.assemble
