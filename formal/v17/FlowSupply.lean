import FlowNeedBase
import FlowSupplyLog
import PhaseDeskProof

/-! Local supplies are computed from the finite log alone. A post key
can be visited before its parents. Its receipt is payable only once
both parents, with their actual challenge and digest, are present. -/
open scoped Classical
noncomputable section
namespace CST2.FlowSupply
open GatePath GateReceipt PhaseRule PhaseKeys WorkNumbers PhaseDeskTyped
open PhaseDeskRates FlowSupplyLog FlowNeedBase
set_option maxHeartbeats 3800000
set_option maxRecDepth 7500

variable {J H P : Type} {Y : J → Type} {r : Profile}
  (D : Codec P Y)

inductive Auth (D : Codec P Y) (L : FlowSupplyLog.Book Y H) : J → Prop
  | ordinary {k : J} (kind : D.decode k = .ordinary) : Auth D L k
  | post (p : P) (c : Receipt) (u v : H)
      (a : Y (D.gate p)) (b : Y (D.work c.challenge c.nonce))
      (gate : L (D.gate p) = some (u,a))
      (work : L (D.work c.challenge c.nonce) = some (v,b))
      (hc : (D.challenge p a).1 = c.challenge)
      (hd : (D.digest c.challenge c.nonce b).1 = c.digest)
      (pass : (low c.digest).val < (D.rate p).2) : Auth D L (D.post p c)

variable (rates : Rates D r) (hr : r ∈ profiles) (parser : Parser H D r)

def code (k : J) (h : H) : Op (Y k) r (charge D r k) :=
  (parser k h).getD (.idle (fallback D rates hr k))

def fromBook (L : FlowSupplyLog.Book Y H) : Supply J :=
  fun k {X} _ f x =>
    Auth D L k ∧ ∃ h y, L k = some (h,y) ∧
      ∃ d : Decoder (Y k) X, ∃ cert : Primitive X r f (charge D r k),
        code D rates hr parser k h = .test d f cert ∧ accepted d y x

variable {L L' : FlowSupplyLog.Book Y H} {k : J}

theorem preserve (le : Keeps L L') (ok : Auth D L k) : Auth D L' k := by
  cases ok with
  | ordinary hk => exact .ordinary hk
  | post p c u v a b g z hc hd pass =>
    exact .post p c u v a b (le _ _ _ g) (le _ _ _ z) hc hd pass

theorem increase (le : Keeps L L') :
    Extends (fromBook D rates hr parser L) (fromBook D rates hr parser L') := by
  rintro j X _ f x ⟨ok,h,y,stored,d,cert,e,a⟩
  exact ⟨preserve D le ok,h,y,le _ _ _ stored,d,cert,e,a⟩

theorem vacant {X : Type} [Fintype X] {f : X → Prop} {x : X} :
    ¬fromBook D rates hr parser (empty Y H) k f x := by
  rintro ⟨_,h,y,hit,_⟩
  contradiction

section Actual
variable [DecidableEq J] (M : FreshOrder.Machine Y H) (s : H) (w : ∀ k, Y k)
  {n t : ℕ}

def supply (M : FreshOrder.Machine Y H) (s : H) (w : ∀ k, Y k)
    (D : Codec P Y) (rates : Rates D r) (hr : r ∈ profiles) (parser : Parser H D r)
    (n : ℕ) : Supply J :=
  fromBook D rates hr parser (book M s w n)

theorem authenticated (ok : Auth D (book M s w n) k) : Checked D w k := by
  cases ok with
  | ordinary hk => exact .ordinary hk
  | post p c u v a b gate work hc hd pass =>
    obtain ⟨_,_,_,_,ha⟩ := visit M s w gate
    obtain ⟨_,_,_,_,hb⟩ := visit M s w work
    subst a
    subst b
    have he : issued D w p c.nonce = c := by
      have hd' := (congrArg (fun j => (D.digest j c.nonce (w (D.work j c.nonce))).1) hc).trans hd
      exact congrArg₂ (fun a b => Receipt.mk a c.nonce b) hc hd'
    rw [← he]
    exact .gated p c.nonce (by rwa [he])

end Actual

section Bind
variable [DecidableEq J] {n t : ℕ}

theorem mono (M : FreshOrder.Machine Y H) (s : H) (w : ∀ k, Y k)
    (D : Codec P Y) (rates : Rates D r) (hr : r ∈ profiles) (parser : Parser H D r)
    (le : n ≤ t) :
    Extends (supply M s w D rates hr parser n) (supply M s w D rates hr parser t) :=
  increase D rates hr parser (later M s w le)

theorem read (M : FreshOrder.Machine Y H) (s : H) (w : ∀ k, Y k)
    (D : Codec P Y) (rates : Rates D r) (hr : r ∈ profiles) (parser : Parser H D r)
    (le : n ≤ t) (k : J) {X : Type} [Fintype X] (f : X → Prop) (x : X)
    (ticket : supply M s w D rates hr parser n k f x) :
    PhaseDeskRead.Read M s D w (dispatch D rates hr parser) t k f x := by
  obtain ⟨ok,h,y,entry,d,cert,sel,value⟩ := ticket
  obtain ⟨i,hi,hf,rfl,rfl⟩ := visit M s w entry
  exact PhaseDeskRead.fresh_read M s D w _ ⟨i,lt_of_lt_of_le hi le⟩ hf
    (authenticated D M s w ok) d cert sel value
end Bind

end CST2.FlowSupply
#print axioms CST2.FlowSupply.preserve
#print axioms CST2.FlowSupply.increase
#print axioms CST2.FlowSupply.vacant
#print axioms CST2.FlowSupply.authenticated
#print axioms CST2.FlowSupply.mono
#print axioms CST2.FlowSupply.read
