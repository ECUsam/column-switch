import IssueGate
import IssueColors
import IssueProtocol
import BearRun

/-! The three gated draws are the two old batches and the last
sample. The typed tests are fixed by the packet. A wire supplies
only a finite-word sampler, frame bounds and its local tariff proof. -/
open scoped Classical
noncomputable section
namespace CST2.IssueRoute
open FramedKey JointCodec FlowOwner GateReceipt IssueCall TensorProfile
open IssueClaim WorkNumbers
set_option maxHeartbeats 3900000
set_option maxRecDepth 19200

abbrev Gates := Fin 3
abbrev Row := Fin 22
abbrev Plain := Fin 23
abbrev Names (t : ℕ) := GateTape.Labels Gates (Ordinary Plain t)
abbrev Keys := K Gates Plain
abbrev Routes := Gates → Receipt

def setup : Keys := .inr (.inr 22)
def plain (i : Row) : Keys := .inr (.inr i.castSucc)
def postKey (q : Routes) (j : Gates) : Keys :=
  .inr (.inl (j,(q j).challenge,(q j).nonce,(q j).digest))

def route (q : Routes) (i : Row) : Keys :=
  if i.val = 3 then postKey q 0 else
  if i.val = 8 then postKey q 1 else
  if i.val = 12 then postKey q 2 else plain i

def batch (i : Gates) : ℕ :=
  if i.val = 0 then 3 else if i.val = 1 then 8 else 12

def taskOf (q : Routes) (i : Gates) := ((q i).challenge,(q i).nonce)
def workId (q : Routes) (z : Digest × Nonce) : ℕ :=
  if h : ∃ i, taskOf q i = z then 26 + h.choose.val else 29

theorem task_id {q : Routes} (sep : Function.Injective (taskOf q)) (i : Gates) :
    workId q (taskOf q i) = 26 + i.val := by
  unfold workId
  split
  · rename_i h
    rw [sep h.choose_spec]
  · rename_i h; exact (h ⟨i,rfl⟩).elim

variable {t p : ℕ} {l : Label} {names : Names t} {u : Family}
    (q : Routes)

def color : J Gates Plain t → ℕ
  | .inr (.inl z) => workId q z
  | .inr (.inr (some (.inl i))) => 23+i.val
  | .inr (.inr (some (.inr (.inl (i,_))))) => batch i
  | .inr (.inr (some (.inr (.inr i)))) => i.val
  | _ => 29

theorem shade (i : Row) :
    color (t:=t) q (idx (route q i)) = i.val := by
  unfold route
  split
  · rename_i h; exact h.symm
  · split
    · rename_i h; exact h.symm
    · split
      · rename_i h; exact h.symm
      · rfl

abbrev Read (l : Label) (names : Names t) (u : Family) (p : ℕ) :=
  Probe l names (IssueProtocol.stage u p)

structure Sampler (l : Label) (names : Names t) (u : Family) (p : ℕ)
    (k : Keys) {T : Type} [Fintype T] (f : T → Prop) where
  n : ℕ
  size : n+1 ≤ KeyWords.size l t (wire names k)
  law : LimbProduct.Schedule (Fin (2^32)) T
  base : T
  cert : PhaseRule.Primitive T (profile u p) f
    (FlowDraw.fee (IssueProtocol.stage u p) (idx (t:=t) k))

def Wire (l : Label) (names : Names t) (u : Family) (p : ℕ) (k : Keys) : Test → Type 1
  | @Test.mk _ _ f _ => Sampler l names u p k f

def probe (k : Keys) : (z : Test) → Wire l names u p k z → Read l names u p
  | @Test.mk T _ f x, s => ⟨⟨k,s.n,s.size,Fin (2^32),T,
      42,KeyWords.bear,s.law,s.base,(s.n+1)*42,le_rfl,f,s.cert,fun _ => ()⟩,x⟩

theorem address (k : Keys) (z : Test) (s : Wire l names u p k z) :
    (probe k z s).d.k = k := by cases z; rfl

theorem claim (k : Keys) (z : Test) (s : Wire l names u p k z) :
    (probe k z s).claim = z := by cases z; rfl

end CST2.IssueRoute
#print axioms CST2.IssueRoute.task_id
#print axioms CST2.IssueRoute.shade
#print axioms CST2.IssueRoute.address
#print axioms CST2.IssueRoute.claim
