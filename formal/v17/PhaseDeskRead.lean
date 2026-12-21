import PhaseDesk

/-! Local admission of an actual read. Any machine visit suffices,
including a lookup after the first visit. Receipt validity checks
the full challenge and full work digest before testing the low word. -/
open scoped Classical
noncomputable section
namespace CST2.PhaseDeskRead
open GatePath GateReceipt PhaseRule PhaseKeys PhaseDeskTyped PhaseDeskTime
open WorkNumbers PhaseHook PhaseDesk
set_option maxHeartbeats 3600000
set_option maxRecDepth 7600

variable {J H P : Type} [DecidableEq J] {Y : J → Type} {r : Profile}
  (M : FreshOrder.Machine Y H) (s : H) (D : Codec P Y)
  (w : ∀ j, Y j) {t : ℕ} {k : J}

structure Access (t : ℕ) (k : J) : Prop where
  visit : ∃ i : Fin t, M.pick (GateOrder.state M w i.val s) = some k
  kind : Checked D w k

omit [DecidableEq J] in
theorem ordinary (i : Fin t) (seen : M.pick (GateOrder.state M w i.val s) = some k)
    (hk : D.decode k = .ordinary) : Access M s D w t k :=
  ⟨⟨i,seen⟩,.ordinary hk⟩

omit [DecidableEq J] in
theorem gated (i : Fin t) (seen : M.pick (GateOrder.state M w i.val s) = some k)
    (p : P) (u : Nonce) (hk : k = D.post p (issued D w p u))
    (pass : (low (issued D w p u).digest).val < (D.rate p).2) :
    Access M s D w t k :=
  ⟨⟨i,seen⟩,hk.symm ▸ Checked.gated p u pass⟩

omit [DecidableEq J] in
theorem receipt (i : Fin t) (seen : M.pick (GateOrder.state M w i.val s) = some k)
    (p : P) (c : Receipt) (hk : D.decode k = .post p c)
    (hc : (D.challenge p (w (D.gate p))).1 = c.challenge)
    (hd : (D.digest c.challenge c.nonce (w (D.work c.challenge c.nonce))).1 = c.digest)
    (pass : (low c.digest).val < (D.rate p).2) : Access M s D w t k := by
  have he : issued D w p c.nonce = c := by
    have he' := (congrArg (fun d => (D.digest d c.nonce (w (D.work d c.nonce))).1) hc).trans hd
    exact congrArg₂ (fun a b => Receipt.mk a c.nonce b) hc he'
  apply gated M s D w i seen p c.nonce
  · rw [he]
    exact (D.post_iff _ _ _).mp hk
  · rwa [he]

theorem touched (a : Access M s D w t k) : k ∈ FreshOrder.keys M w t s := by
  obtain ⟨i,hi⟩ := a.visit
  exact seen_before M s w i hi

def use (a : Access M s D w t k) : Use M s D w t :=
  ⟨k,touched M s D w a,a.kind⟩

theorem no_later (a : Access M s D w t k) (i : Fin t)
    (seen : M.pick (GateOrder.state M w i.val s) = some k) :
    index M s D w (use M s D w a) ≤ i := by
  by_contra! lt
  have missed := (exact_key M s D w (use M s D w a)).2
  apply missed
  exact seen_before M s w ⟨i.val,lt⟩ seen

variable (A : Dispatch H D r) {U : Type} [Fintype U] {f : U → Prop} {x : U}

/-- The selected instruction is matched before the answer is supplied.
The predicate is carried by that instruction, not inferred from a hit. -/
structure Read (t : ℕ) (k : J) (f : U → Prop) (x : U) : Prop where
  access : Access M s D w t k
  detail : ∃ d : Decoder (Y k) U, ∃ cert : Primitive U r f (charge D r k),
    issuedOp M s D A t w k = .test d f cert ∧ accepted d (w k) x

theorem raw (a : Access M s D w t k) (e : Y k ≃ U)
    (cert : Primitive U r f (charge D r k))
    (sel : issuedOp M s D A t w k = .test (.raw e) f cert) (read : e (w k) = x) :
    Read M s D w A t k f x :=
  ⟨a,.raw e,cert,sel,read⟩

theorem prefix_read (a : Access M s D w t k) {W : Type} [Fintype W] [Nonempty W] {n : ℕ}
    (e : Y k ≃ (Fin n → W)) (p : LimbProduct.Schedule W U) (base : U)
    (cert : Primitive U r f (charge D r k))
    (sel : issuedOp M s D A t w k = .test (.words e p base) f cert)
    {j : ℕ} (hj : j ≤ n)
    (read : LimbSampling.run j (LimbProduct.program p) (LimbCutoff.take hj (e (w k))) = some x) :
    Read M s D w A t k f x :=
  ⟨a,.words e p base,cert,sel,j,hj,read⟩

theorem fresh_read (i : Fin t) (hi : fresh M s w i.val k) (hk : Checked D w k)
    (d : Decoder (Y k) U) (cert : Primitive U r f (charge D r k))
    (sel : A.select k (GateOrder.state M w i.val s) (erase k w) = .test d f cert)
    (out : accepted d (w k) x) : Read M s D w A t k f x :=
  ⟨⟨⟨i,hi.1⟩,hk⟩,d,cert,(at_step M s D A t w k i.isLt hi).trans sel,out⟩

theorem align [∀ j, Nonempty (Y j)] (h : Read M s D w A t k f x) :
    Aligned D (desk M s D A t) w k f x := by
  obtain ⟨d,cert,sel,out⟩ := h.detail
  exact aligned M s D A t w k d cert sel out

end CST2.PhaseDeskRead
#print axioms CST2.PhaseDeskRead.ordinary
#print axioms CST2.PhaseDeskRead.gated
#print axioms CST2.PhaseDeskRead.receipt
#print axioms CST2.PhaseDeskRead.touched
#print axioms CST2.PhaseDeskRead.no_later
#print axioms CST2.PhaseDeskRead.raw
#print axioms CST2.PhaseDeskRead.prefix_read
#print axioms CST2.PhaseDeskRead.fresh_read
#print axioms CST2.PhaseDeskRead.align
