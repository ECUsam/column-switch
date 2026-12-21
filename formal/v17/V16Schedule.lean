import GateAssemble
import DualCharges

/-! Derive the Hybrid docket audit under an arbitrary adaptive machine.
The certificate at a fresh key only bounds resampling that coordinate.
The history, guessed receipts and gate prices are reconstructed below. -/
open Finset Function
open scoped Classical
noncomputable section
namespace CST2.V16Schedule
open GateReceipt GateOrder GatePath FreshOrder GateTiming FreshLedger GateRecall
open GateAssemble (same_book same_path)
open HybridLocal DualCharges DualRegister DualDocket

set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

/-- The fold starts at zero. This is the only possible extra value. -/
theorem max_cases (l : List ℚ) :
    WorkNumbers.maximum l = 0 ∨ WorkNumbers.maximum l ∈ l := by
  induction l with
  | nil => exact .inl rfl
  | cons a l ih =>
    change max a (WorkNumbers.maximum l) = 0 ∨ max a (WorkNumbers.maximum l) ∈ a :: l
    rcases max_choice a (WorkNumbers.maximum l) with ha|hl
    · exact .inr (List.mem_cons.mpr (.inl ha))
    · rw [hl]
      exact ih.imp_right fun h => List.mem_cons.mpr (.inr h)

/-- The nongated list contains the nonnegative 1/Q fee. Thus its
maximum is itself an admissible tariff, even in the zero case. -/
theorem beta_mem (p : ℕ) (r : Profile) : beta p r ∈ nongated p r := by
  have hm : 1 / Q p ∈ nongated p r := by
    unfold nongated
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil]
    tauto
  rcases max_cases (nongated p r) with hz|hin
  · have hle : 1 / Q p ≤ beta p r := key hm
    have he : beta p r = 1 / Q p := le_antisymm
      (by change beta p r = 0 at hz; rw [hz]; unfold Q; positivity) hle
    exact he.symm ▸ hm
  · exact hin

variable {Spec F K : Type} [Field F] [Field K] [Fintype F] [Fintype K]
    [Algebra F K] {p : ℕ} [CharP F p] {c : Config Spec F K p}
    {J P S : Type} [DecidableEq J] {Y : J → Type} [∀ i, Fintype (Y i)]
    {t : ℕ} (M : Machine Y S) (s : S) (D : Codec P Y)
    (z : (∀ j, Y j) → Result c t)

/-- Only a test at the current fresh stream key is required.
The test may depend on every coordinate except its own answer. -/
structure Cover : Prop where
  rate : ∀ a, D.rate a ∈ etas p .hybrid ∧ 0 ≤ (D.rate a).1
  active : ∀ i w, event z i w → stream (slot M s w D i.val)
  valid_post : ∀ i w a e, slot M s w D i.val = .post a e → event z i w →
    valid (book M s w D t) a e
  ordinary : ∀ i w k, fresh M s w i.val k → stream (D.decode k) →
    (∀ a e, D.decode k ≠ .post a e) → paid (event z i) (beta p .hybrid) k w
  post : ∀ i w a e, slot M s w D i.val = .post a e →
    paid (event z i) (D.rate a).1 (D.post a e) w

variable {i : Fin t} {x : ∀ j, Y j} {a : P} {e : Receipt}

theorem active_key (h : Cover M s D z) (i : Fin t) (x : ∀ j, Y j)
    (hn : i ∉ (run M s D t x).keys) (w : ∀ j, Y j)
    (hy : (history M i.val s).r x w) (hf : event z i w) : False := by
  apply hn
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  change stream (slot M s x D i.val)
  rw [same M s x D hy]
  exact h.active i w hf

theorem accepted (h : Cover M s D z) (i : Fin t) (x : ∀ j, Y j)
    (hk : i ∈ (run M s D t x).known) :
    direct M s i.val x (event z i) ((run M s D t x).η ((run M s D t x).owner i)) := by
  obtain ⟨a,e,hi,_,hg,_⟩ := witnesses (book M s x D t) (mem_filter.mp hk).2
  have he : (run M s D t x).η ((run M s D t x).owner i) = (D.rate a).1 := by
    change (price (book M s x D t) (owner (book M s x D t) i)).1 = _
    rw [price,hg]
    rfl
  rw [he]
  exact ⟨D.post a e,((at_post M s x D _ a e).mp hi).2,
    fun w hw => h.post i w a e ((same M s x D hw).symm.trans hi)⟩

theorem guessed (h : Cover M s D z) (w : ∀ j, Y j)
    (hw : slot M s w D i.val = .post a e) :
    paid (event z i) (xi p .hybrid) (D.post a e) w := by
  obtain ⟨f,hq,hs⟩ := h.post i w a e hw
  exact ⟨f,hq.trans (gated (h.rate a).1).2,hs⟩

theorem unseen_gate (h : Cover M s D z)
    (hi : slot M s x D i.val = .post a e)
    (hg : D.gate a ∉ keys M x i.val s) :
    pending M s i.val x (event z i) (2^256) (xi p .hybrid) := by
  have hn : D.gate a ≠ D.post a e := by
    intro he
    have g := (D.gate_iff (D.post a e) a).mpr he.symm
    rw [(D.post_iff _ a e).mpr rfl] at g
    contradiction
  refine ⟨D.gate a,D.post a e,hg,((at_post M s x D _ a e).mp hi).2,hn,
    D.rest a,D.pos a,D.challenge a,e.challenge,?_,?_⟩
  · exact fun w hy hf => (h.valid_post i w a e ((same M s x D hy).symm.trans hi) hf).1
  · exact fun w hy _ => guessed M s D z h w ((same M s x D hy).symm.trans hi)

theorem unseen_work (h : Cover M s D z)
    (hi : slot M s x D i.val = .post a e)
    (hw : D.work e.challenge e.nonce ∉ keys M x i.val s) :
    pending M s i.val x (event z i) (2^256) (xi p .hybrid) := by
  have hn : D.work e.challenge e.nonce ≠ D.post a e := by
    intro he
    have g := (D.work_iff (D.post a e) e.challenge e.nonce).mpr he.symm
    rw [(D.post_iff _ a e).mpr rfl] at g
    contradiction
  refine ⟨D.work e.challenge e.nonce,D.post a e,hw,((at_post M s x D _ a e).mp hi).2,hn,
    1,by decide,D.digest e.challenge e.nonce,e.digest,?_,?_⟩
  · exact fun w hy hf => (h.valid_post i w a e ((same M s x D hy).symm.trans hi) hf).2.1
  · exact fun w hy _ => guessed M s D z h w ((same M s x D hy).symm.trans hi)

theorem invalid_receipt (hR : Recall M s D) (h : Cover M s D z)
    (hi : slot M s x D i.val = .post a e)
    (hg : D.gate a ∈ keys M x i.val s) (hw : D.work e.challenge e.nonce ∈ keys M x i.val s)
    (hn : i ∉ (run M s D t x).known)
    (w : ∀ j, Y j) (hy : (history M i.val s).r x w) (hf : event z i w) : False := by
  obtain ⟨hc,hd,hl⟩ := h.valid_post i w a e ((same M s x D hy).symm.trans hi) hf
  apply hn
  exact mem_filter.mpr ⟨mem_univ _,a,e,hi,
    ⟨(hR.gate _ x w hy a hg).trans hc,(hR.work _ x w hy _ _ hw).trans hd,hl⟩,
    (previous_gate M s x D i a).mpr hg,(previous_work M s x D i _ _).mpr hw⟩

theorem remaining (hR : Recall M s D) (h : Cover M s D z)
    (i : Fin t) (x : ∀ j, Y j) (hk : i ∈ (run M s D t x).keys)
    (hn : i ∉ (run M s D t x).known) :
    direct M s i.val x (event z i) (beta p .hybrid) ∨ pending M s i.val x (event z i) (2^256) (xi p .hybrid) := by
  by_cases hp : ∃ a e, slot M s x D i.val = .post a e
  · obtain ⟨a,e,hi⟩ := hp
    by_cases hg : D.gate a ∈ keys M x i.val s
    · by_cases hw : D.work e.challenge e.nonce ∈ keys M x i.val s
      · have hj := ((at_post M s x D _ a e).mp hi).2
        left
        refine ⟨D.post a e,hj,?_⟩
        intro w hy
        refine ⟨⟨fun _ => False,0,by simp [ProductAverage.prob]⟩,
          (bounds p .hybrid c.prime).2.1,?_⟩
        exact fun b hb => invalid_receipt M s D z hR h hi hg hw hn _
          ((GateOrder.absent M hj w b).mpr hy) hb
      · exact Or.inr (unseen_work M s D z h hi hw)
    · exact Or.inr (unseen_gate M s D z h hi hg)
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

theorem transfer (h : Cover M s D z) :
    Cover (record M) (start s) D z where
  rate := h.rate
  active i w hf := by
    rw [same_slot]
    exact h.active i w hf
  valid_post i w a e he hf := by
    rw [same_slot] at he
    rw [same_book]
    exact h.valid_post i w a e he hf
  ordinary i w k hf hs hn := by
    unfold fresh at hf
    rw [same_pick,show keys (record M) w i.val (start s) = keys M w i.val s from
      keys_eq M s w i.val _] at hf
    exact h.ordinary i w k hf hs hn
  post i w a e he := by
    rw [same_slot] at he
    exact h.post i w a e he

theorem tariff (h : Cover M s D z) (x : ∀ j, Y j) (i : Fin t)
    (hi : i ∈ (run M s D t x).gates) :
    0 ≤ (run M s D t x).η i ∧
      ((run M s D t x).η i, (run M s D t x).g i) ∈ etas p .hybrid := by
  obtain ⟨a,ha⟩ := (mem_filter.mp hi).2
  change 0 ≤ (price (book M s x D t) i).1 ∧ price (book M s x D t) i ∈ _
  simp only [price,ha]
  exact ⟨(h.rate a).2,(h.rate a).1⟩

variable [Fintype J] [∀ j, Nonempty (Y j)] (h : Cover M s D z)

/-- No recall assumption on the machine. Additional memory only refines
the conditioning, leaving exactly its original path in the audit. -/
def audit : Audit z where
  path := run M s D t
  hist i := history (record M) i.val (start s)
  tariff := tariff M s D z h
  beforeGate := by
    rw [← same_path M s D t]
    exact gate_step (record M) (start s) D (recalls M s D)
  beforeWork := by
    rw [← same_path M s D t]
    exact work_step (record M) (start s) D (recalls M s D)
  label := by
    rw [← same_path M s D t]
    intro i x hg
    exact FreshLedger.label (record M) (start s) i.val x (labels _ _ D i x hg)
  low := by
    rw [← same_path M s D t]
    intro i x hw
    exact FreshLedger.low (record M) (start s) i.val x (lows _ _ D i x hw)
  inactive := by
    rw [← same_path M s D t]
    exact active_key _ _ D z (transfer M s D z h)
  postKey := by
    rw [← same_path M s D t]
    intro i x hk
    exact FreshLedger.known (record M) (start s) i.val x
      (accepted _ _ D z (transfer M s D z h) i x hk)
  otherKey := by
    rw [← same_path M s D t]
    intro i x hk hn
    rcases remaining _ _ D z (recalls M s D) (transfer M s D z h) i x hk hn with known|unknown
    · exact .inl ⟨_,beta_mem p .hybrid,FreshLedger.known (record M) (start s) i.val x known⟩
    · exact .inr (FreshLedger.unknown_key (record M) (start s) i.val x unknown)

theorem audit_path : (audit M s D z h).path = run M s D t := rfl

end CST2.V16Schedule
