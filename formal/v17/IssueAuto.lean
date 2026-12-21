import IssueBank
import IssueEndFees

/-! A row supplies a finite-word sampler on the actual test alphabet.
Primitive certificates are taken from the single list in transcript
order. The codec has no field for a fee or a proof of the primitive. -/
open scoped Classical
noncomputable section
namespace CST2.IssueAuto
open FramedKey JointCodec FlowOwner TensorProfile WorkNumbers IssueClaim
open IssueRoute IssueEndFees
set_option maxHeartbeats 2700000
set_option maxRecDepth 14000

variable {t p : ℕ} {l : Label} {names : Names t} {u : Family}
    {q : Routes} {zs : List Test}

def alphabet : Test → Type
  | @Test.mk T _ _ _ => T

@[instance_reducible] def finite : ∀ z : Test, Fintype (alphabet z)
  | @Test.mk _ h _ _ => h

structure Codec (l : Label) (names : Names t) (k : Keys) (z : Test) where
  n : ℕ
  size : n+1 ≤ KeyWords.size l t (wire names k)
  law : @LimbProduct.Schedule (Fin (2^32)) (alphabet z) inferInstance (finite z)
  base : alphabet z

def tariffs (t : ℕ) (u : Family) (p : ℕ) (q : Routes) : List ℚ :=
  List.ofFn fun i : Row => FlowDraw.fee (IssueProtocol.stage u p) (idx (t:=t) (route q i))

theorem length : (tariffs t u p q).length = 22 := List.length_ofFn

theorem rate (i : Row) :
    (tariffs t u p q).get (Fin.cast length.symm i) =
      FlowDraw.fee (IssueProtocol.stage u p) (idx (t:=t) (route q i)) := by
  unfold tariffs
  rw [List.get_ofFn]
  rfl

theorem lookup (h : zs.length = 22)
    (rates : List.Forall₂ (Priced (profile u p)) zs (tariffs t u p q)) (i : Row) :
    Priced (profile u p) (zs.get (Fin.cast h.symm i))
      (FlowDraw.fee (IssueProtocol.stage u p) (idx (t:=t) (route q i))) := by
  rw [← rate]
  exact rates.get (i:=i.val) (by rw [h]; exact i.isLt) (by rw [length]; exact i.isLt)

def attach {k : Keys} {z : Test} (w : Codec l names k z)
    (c : Priced (profile u p) z (FlowDraw.fee (IssueProtocol.stage u p) (idx (t:=t) k))) :
    Wire l names u p k z := by
  cases z with
  | mk f x => exact ⟨w.n,w.size,w.law,w.base,c⟩

def table (h : zs.length = 22)
    (w : ∀ i : Row, Codec l names (route q i) (zs.get (Fin.cast h.symm i)))
    (rates : List.Forall₂ (Priced (profile u p)) zs (tariffs t u p q)) :
    IssueBank.Table l names u p q zs :=
  ⟨h,fun i => attach (w i) (lookup h rates i)⟩
end CST2.IssueAuto
#print axioms CST2.IssueAuto.length
#print axioms CST2.IssueAuto.rate
#print axioms CST2.IssueAuto.lookup
