import JointWire
import JointProgram
import KeyWords
import PhaseKeys

/-! All indices for an actual opening, receipt or ordinary stream have
distinct serialized keys. Select their coordinates in the grouped
product by inverting this injection on its image. Extra addresses on
the tape are never used to read a named key. -/
open scoped Classical
noncomputable section
namespace CST2.FlowOwner
open FramedKey StreamFramed JointCodec ConcreteTrace
set_option maxHeartbeats 3200000
set_option maxRecDepth 11000

variable {P R : Type} {t n : ℕ}

def idx (k : K P R) : J P R t := .inr (.inr (some k))

theorem idx_injective : Function.Injective (idx (P:=P) (R:=R) (t:=t)) := by
  intro k j h
  exact Option.some.inj (Sum.inr.inj (Sum.inr.inj h))

theorem stream (k : K P R) : GateReceipt.stream (JointCodec.decode (idx (t:=t) k)) := by
  rcases k with p|⟨p,c,u,d⟩|r <;> exact True.intro

variable (l : Label) (labels : GateTape.Labels P (Ordinary R t))

def wire (k : K P R) : Key := JointWire.key labels (serial P R t (idx k))

theorem message (k : K P R) :
    GateTape.message l labels (serial P R t (idx k)) = FramedKey.encode l (wire labels k) :=
  JointWire.message labels l _ (stream (t:=t) k)

theorem injective (l : Label) (labels : GateTape.Labels P (Ordinary R t))
    {k j : K P R} (h : wire labels k = wire labels j) : k = j := by
  apply idx_injective (t:=t)
  apply (serial P R t).injective
  apply GateTape.message_inj l labels
  rw [message,message,h]

variable [Nonempty (K P R)]

def owner (a : Address l t) : K P R :=
  if h : ∃ k, wire labels k = a.val.1 then h.choose else Classical.arbitrary _

theorem own_key (k : K P R) (a : Address l t) (ha : a.val.1 = wire labels k) :
    owner l labels a = k := by
  have h : ∃ j, wire labels j = a.val.1 := ⟨k,ha.symm⟩
  rw [owner,dite_eq_left h]
  exact injective l labels (h.choose_spec.trans ha)

theorem own (k : K P R) (i : Fin (KeyWords.size l t (wire labels k))) :
    owner l labels (KeyWords.addr (wire labels k) i) = k :=
  own_key l labels k _ rfl

def cell (k : K P R) (i : Fin (KeyWords.size l t (wire labels k))) :
    StreamGroup.Cell (JointSpace.group (owner l labels)) (idx k) :=
  ⟨KeyWords.addr (wire labels k) i,by unfold JointSpace.group; rw [own]; rfl⟩

theorem cell_injective (k : K P R) : Function.Injective (cell l labels k) :=
  fun _ _ h => Fin.ext (congrArg (fun a => a.val.val.2) h)

variable {X B : Type}

def readAt (k : K P R) (u : JointSpace.Y (owner l labels) X B (idx k))
    (i : Fin (KeyWords.size l t (wire labels k))) : PadKey.Block :=
  u.1 (cell l labels k i)

def read (k : K P R) (h : n+1 ≤ KeyWords.size l t (wire labels k))
    (u : JointSpace.Y (owner l labels) X B (idx k)) (i : Fin (n+1)) : PadKey.Block :=
  readAt l labels k u (Fin.castLE h i)

section Gate
variable (fit : ∀ p, (PadKey.padded l (labels.gate p)).length ≤ t)

omit [Nonempty (K P R)] in
include fit in
theorem fits (p : P) : (PadKey.reversePath l (labels.gate p,0)).length ≤ t := by
  simpa [PadKey.reversePath] using fit p

def first : JointCodec.First (owner l labels) :=
  JointCodec.firstCell _ labels (fits l labels fit)
    (fun p => own_key l labels (.inl p) _ rfl)

variable [DecidableEq (K P R)] {r : WorkNumbers.Profile}
    (stage : P → PhaseKeys.StageId r)

def codec (l : Label) (labels : GateTape.Labels P (Ordinary R t)) (X B : Type)
    (fit : ∀ p, (PadKey.padded l (labels.gate p)).length ≤ t)
    (stage : P → PhaseKeys.StageId r) :
    GatePath.Codec P (JointSpace.Y (owner l labels) X B) :=
  JointCodec.codec _ X B (first l labels fit) (fun p => PhaseKeys.tariff (stage p))

theorem price (p : P) :
    (codec l labels X B fit stage).rate p = PhaseKeys.tariff (stage p) := rfl

theorem challenge (p : P) (u : JointSpace.Y (owner l labels) X B (JointCodec.gate p)) :
    ((codec l labels X B fit stage).challenge p u).1.val =
      readLE (List.ofFn (JointBlock.head (u.1 (first l labels fit p)))) :=
  JointCodec.challenge _ X B (first l labels fit) _ p u

end Gate

theorem located {I : Type} (f : Address l t → I) {j : JointSpace.Index I t}
    (v : executions (JointSpace.Y f X B)) (a : StreamGroup.Cell (JointSpace.group f) j) :
    (v j).1 a = (v (JointSpace.group f a.val)).1 ⟨a.val,rfl⟩ := by
  rcases a with ⟨a,rfl⟩
  rfl

variable {H S U : Type} [Fintype X] [Nonempty X] [Nonempty U]
    (plan : TreeProgram.Plan (JointSpace.Private X) H S B digest t)
    (c : TreeMachine.Other (JointSpace.Private X) digest t → JointProgram.Query U)
    (ht : t ≤ 2^128)

theorem sampleAt (k : K P R)
    (w : executions (JointProgram.Cells plan c ht (owner l labels)))
    (i : Fin (KeyWords.size l t (wire labels k))) :
    readAt l labels k (w (idx k)) i =
      ((JointProgram.sample plan c ht (owner l labels) w).1
        (KeyWords.addr (wire labels k) i)).1 :=
  located l _ w (cell l labels k i)

theorem sample (k : K P R) (h : n+1 ≤ KeyWords.size l t (wire labels k))
    (w : executions (JointProgram.Cells plan c ht (owner l labels))) (i : Fin (n+1)) :
    read l labels k h (w (idx k)) i =
      ((JointProgram.sample plan c ht (owner l labels) w).1
        (KeyWords.addr (wire labels k) (Fin.castLE h i))).1 :=
  sampleAt l labels plan c ht k w (Fin.castLE h i)

theorem trace (k : K P R) (h : n+1 ≤ KeyWords.size l t (wire labels k))
    (w : executions (JointProgram.Cells plan c ht (owner l labels))) (i : Fin (n+1))
    {z : PadKey.Block × PermPath.Capacity}
    (path : PermLog.Trace PermPath.xorRate (JointProgram.edges plan c ht (owner l labels) w) z
      (PadKey.reversePath l (wire labels k,i.val))) :
    read l labels k h (w (idx k)) i = z.1 := by
  obtain ⟨_,hr⟩ := (JointProgram.law plan c l ht).read _ _ _ _ path
  exact (sample l labels plan c ht k h w i).trans hr.symm

end CST2.FlowOwner
#print axioms CST2.FlowOwner.idx_injective
#print axioms CST2.FlowOwner.stream
#print axioms CST2.FlowOwner.message
#print axioms CST2.FlowOwner.injective
#print axioms CST2.FlowOwner.own_key
#print axioms CST2.FlowOwner.own
#print axioms CST2.FlowOwner.cell_injective
#print axioms CST2.FlowOwner.fits
#print axioms CST2.FlowOwner.price
#print axioms CST2.FlowOwner.challenge
#print axioms CST2.FlowOwner.located
#print axioms CST2.FlowOwner.sampleAt
#print axioms CST2.FlowOwner.sample
#print axioms CST2.FlowOwner.trace
