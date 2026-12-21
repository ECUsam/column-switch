import SlotProof
import LimbFees

/-! Local protocol evidence. An explanation may use an already decoded
alphabet, or a completed prefix of a word tape with rejection. In either
case the charge is derived from a protocol-specific case, not a bound on
the event or an arbitrary oracle test. -/
open scoped Classical
noncomputable section
namespace CST2.ProfileLedger
open GateReceipt GatePath FreshOrder WorkNumbers SlotProof
set_option maxHeartbeats 2200000
set_option maxRecDepth 6800

variable {J P H : Type} [DecidableEq J] {Y : J → Type} [∀ j, Fintype (Y j)]
  {r : Profile} {t : ℕ}

inductive ReadAt (k : J) (w : ∀ j, Y j) (event : (∀ j, Y j) → Prop)
    (r : Profile) (price : ℚ) : Prop where
  | decoded (h : Case k w event r price)
  | words {W Z : Type} [Fintype W] [Nonempty W] [Fintype Z] {n : ℕ}
      (e : Y k ≃ (Fin n → W)) (p : LimbProduct.Schedule W Z)
      (base : Z) (test : Z → Prop)
      (localCase : Case (Y:=fun _ : Unit => Z) () (fun _ => base)
        (fun z => test (z ())) r price)
      (reads : ∀ b, event (Function.update w k b) →
        ∃ j, ∃ hj : j ≤ n, ∃ z,
          LimbSampling.run j (LimbProduct.program p) (LimbCutoff.take hj (e b)) = some z ∧ test z)

theorem price {k : J} {w : ∀ j, Y j} {event : (∀ j, Y j) → Prop} {cost : ℚ}
    (hr : r ∈ profiles) (h : ReadAt k w event r cost) : FreshLedger.paid event cost k w := by
  cases h with
  | decoded h => exact SlotProof.paid k w event r hr h
  | words e p base test localCase reads =>
    obtain ⟨f,hf,hg⟩ := SlotProof.paid _ _ _ r hr localCase
    apply LimbFees.paid event k w e p f hf
    intro b hb
    obtain ⟨j,hj,z,he,ht⟩ := reads b hb
    exact ⟨j,hj,z,he,hg z (by simpa using ht)⟩

def validSlot (book : Book P t) : Kind P → Prop
  | .ordinary => True
  | .post a receipt => valid book a receipt
  | _ => False

variable (M : Machine Y H) (s : H) (D : Codec P Y) (event : Fin t → (∀ j, Y j) → Prop)

/-- Prefixes identify a gate by stage. Work and gate-challenge inputs
do not themselves carry extraction tests. Repeated lookups are idle. -/
structure Parsed (r : Profile) : Prop where
  rates : ∀ a, D.rate a = (sampling r.last,r.last.g) ∨
    ∃ o v, (o,v) ∈ StageFees.adjacent r ∧ D.rate a = (StageFees.eta r o,o.g)
  tag : ∀ i w, event i w → validSlot (book M s w D t) (slot M s w D i.val)
  ordinary : ∀ i w k, fresh M s w i.val k → D.decode k = .ordinary →
    ReadAt k w (event i) r (beta r)
  gated : ∀ i w a e, slot M s w D i.val = .post a e →
    ReadAt (D.post a e) w (event i) r (D.rate a).1

omit [∀ j, Fintype (Y j)] in
theorem rates (hr : r ∈ profiles) (h : Parsed M s D event r) (p : P) :
    D.rate p ∈ etas r ∧ 0 ≤ (D.rate p).1 := by
  rcases h.rates p with he | ⟨o,v,hv,he⟩
  · rw [he]
    refine ⟨List.mem_append_right _ (List.mem_singleton_self _),?_⟩
    change 0 ≤ sampling r.last
    rw [← (EndFees.prices hr).2.1]
    exact pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _
  · rw [he]
    have hm := (List.of_mem_zip hv).1
    obtain ⟨_,_,_,_,_,_,_,hn,_⟩ := StageFees.verified hr hv
    exact ⟨List.mem_append_left _ (List.mem_map.mpr ⟨o,hm,rfl⟩),hn⟩

theorem cover (hr : r ∈ profiles) (h : Parsed M s D event r) :
    GateLocal.Cover M s D event r where
  rate := rates M s D event hr h
  active i w hf := by
    have a := h.tag i w hf
    cases he : slot M s w D i.val <;> simp [he,validSlot,stream] at a ⊢
  valid_post i w a e he hf := by
    have b := h.tag i w hf
    rw [he] at b
    exact b
  ordinary i w k hk hs hn := by
    cases hslot : D.decode k with
    | ordinary => exact price hr (h.ordinary i w k hk hslot)
    | post a e => exact (hn a e hslot).elim
    | gate a =>
      apply price hr
      apply ReadAt.decoded
      refine Case.empty (WorkNumbers.certificate hr).2.2.2.1 ?_
      intro y hy
      have hmem := GateOrder.absent M hk.2 w y
      have hh := hmem.mpr (show (GateOrder.history M i.val s).r w w from rfl)
      have he := (GatePath.same M s w D hh).symm.trans ((current M s w D hk).trans hslot)
      have ha := h.tag i (Function.update w k y) hy
      rw [he] at ha
      exact ha
    | work _ _ | idle => rw [hslot] at hs; exact hs.elim
  post i w a e he := price hr (h.gated i w a e he)

end CST2.ProfileLedger
#print axioms CST2.ProfileLedger.price
#print axioms CST2.ProfileLedger.rates
#print axioms CST2.ProfileLedger.cover
