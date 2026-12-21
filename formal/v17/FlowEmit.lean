import FlowEmitPath
import OpeningFile

/-! Build a packet locally. The anchor and projection are receipt values.
The tail uses those very rows, addresses, and projection coefficients.
The Merkle archive is indexed by the assembled head input. -/
open scoped Classical
noncomputable section
namespace CST2.FlowEmit
open Tensor Lift Coordinates RecordGeometry CST2.Bind Head
open FlowEmitBase FlowNeedBase TensorProfile GeneratedSetup
set_option maxHeartbeats 4500000
set_option maxRecDepth 12500
variable {J : Type} {Q : Supply J}

structure Input (Q : Supply J) (F L C : Type) [Field F] [Fintype F]
    [Field L] [Algebra F L] [Fintype L] [Fintype C]
    (a b : ℕ) (G : Fin 65536 → Fin 16384 → F) (T : ℕ) where
  width : 2^b ≤ 16384
  visible : ℕ
  addr : Fin visible ↪ Fin 65536
  Y : Fin visible → Word Bool a → F
  z : Slip Q (fun z => ¬Valid L (HeadRead.selected G width addr) Y T (7*2^53) z)
  v : L
  q₀ : Claim F L a b
  q : C → Claim F L a b
  w : Slip Q (fun w => w ∈ sampleFailures (HeadRead.selected G width addr) Y T q₀ q)
  star : C
  val : Word Bool a → L
  view : FinishHead.View F L C a b
  answer : L
  count : ℕ
  tail : FlowEmitPath.Built Q L
    (FinishHead.state (HeadRead.selected G width addr) Y q₀ q w.value addr) T count

variable {S B R F L C : Type} [Field F] [Fintype F]
    [Field L] [Algebra F L] [Fintype L] [Fintype C]
    {a b p T : ℕ} {G : Fin 65536 → Fin 16384 → F} {u : Family} {x : World F u}

def input (i : Input Q F L C a b G T) : HeadRead.Input F L C a b G T :=
  ⟨i.width,i.visible,i.addr,i.Y,i.z.value,i.v,i.q₀,i.q,i.w.value,i.star,
    i.val,i.view,i.answer,i.count,FlowEmitPath.erase i.tail⟩

theorem head (i : Input Q F L C a b G T) :
    FlowNeed.Need Q (HeadRead.read (input i)) :=
  ⟨read i.z,fun _ => ⟨read i.w,fun _ => FlowEmitPath.need i.tail⟩⟩

structure Packet (Q : Supply J) (S B R F L C : Type) [Field F] [Fintype F]
    [Field L] [Algebra F L] [Fintype L] [Fintype C]
    (a b p : ℕ) (u : Family) (x : World F u) where
  header : Input Q F L C a b (OpeningFile.matrix F u x) (profile u p).head.T
  archive : HeadAuth.Archive S B (input header)
  tail : List (OpeningFile.Request S B R)

def emit (v : Packet Q S B R F L C a b p u x) : OpeningFile.Packet S B R F L C a b p u x :=
  ⟨input v.header,v.archive,v.tail⟩

theorem need (v : Packet Q S B R F L C a b p u x) :
    FlowNeed.Need Q (HeadRead.read (emit v).input) :=
  head v.header

theorem of_eq (v : Packet Q S B R F L C a b p u x)
    {r : OpeningFile.Packet S B R F L C a b p u x} (eq : emit v = r) :
    FlowNeed.Need Q (HeadRead.read r.input) := by
  subst r
  exact need v
end CST2.FlowEmit
#print axioms CST2.FlowEmit.head
#print axioms CST2.FlowEmit.need
#print axioms CST2.FlowEmit.of_eq
