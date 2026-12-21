import FlowEmit

/-! Transport typed paths along growing supplies. The terminal list is
an index of its receipt derivation and is unchanged. A switch preserves
its complete tape, keys, model, and both endpoint states. -/
open scoped Classical
noncomputable section
namespace CST2.IssueMapPath
open FlowNeedBase FlowEmitBase FlowEmitEnd FlowEmitTurn FlowEmitPath
open Tensor HonestRun ReverseBatch ReverseFold DrawLaw BatchLaw ReplyModel
set_option maxHeartbeats 2600000
set_option maxRecDepth 9000

variable {J : Type} {Q Q' : Supply J} (ext : Extends Q Q')

section Terminal
variable {E : Type} [Field E] [Fintype E]
    {k T n : ℕ} {x y : Vec E k} {t : Word E k} {fs : List (Packet E)}

include ext in
def folds (p : Folds Q E x y t fs) : Folds Q' E x y t fs := by
  induction p with
  | nil x y => exact .nil x y
  | cons x y g early r rest ih =>
    exact .cons x y g early (FlowEmitBase.lift ext r) ih

variable {a : State E (Vec E k) n}

def terminal (p : Final Q a T) : Final Q' a T :=
  ⟨p.samples,p.x,p.y,FlowEmitBase.lift ext p.draw,FlowEmitBase.lift ext p.batch,p.challenges,p.packets,
    folds ext p.rounds⟩

theorem last_same (p : Final Q a T) : last (terminal ext p) = last p := rfl

end Terminal

section Switch
variable {E I V W A U B : Type} [Field E] [Fintype E] [Fintype I]
    [AddCommGroup V] [Module E V] [Fintype V]
    [AddCommGroup W] [Module E W] [Fintype W]
    [AddCommGroup A] [Module E A] [Fintype A]
    [AddCommGroup U] [Module E U] [AddCommGroup B] [Module E B]
    {n m N s R T : ℕ}
    {f : Step E (Fin n) V U} {g : Step E (Fin n) W B} {j : Step E (Fin n) A E}
    {e : (Fin m → E) ≃ₗ[E] Pair E V}
    {v : Tape (Fin R → E) (Batch E I N s) E}

variable {d : Data E (Fin R → E) I N s} {T₀ : ℕ}

def group (u : Group Q f g j e v d T₀ T) : Group Q' f g j e v d T₀ T :=
  ⟨u.model,u.X,u.finite,u.coord,u.pos,
    fun i => letI := u.finite i; FlowEmitBase.lift ext (u.slip i),u.separate,u.decode⟩

theorem key (u : Group Q f g j e v d T₀ T) (i : Fin 5) :
    letI := u.finite i; letI := (group ext u).finite i; ((group ext u).slip i).key = (u.slip i).key := rfl
end Switch

variable {E Y : Type} [Field E] [Fintype E]
    {N T d : ℕ} {a : State E Y N}

include ext in
def transport (p : Built Q E a T d) :
    {v : Built Q' E a T d // erase v = erase p} := by
  induction p with
  | last u =>
    exact ⟨.last (terminal ext u),last_same ext u⟩
  | step f g j u π shift flat e κ w key batch l k hd hg hj hdt receipts rest ih =>
    refine ⟨.step f g j u π shift flat e κ w key batch l k hd hg hj hdt
      (group ext receipts) ih.val,?_⟩
    rw [erase,erase,ih.property]

def built (p : Built Q E a T d) : Built Q' E a T d := (transport ext p).val

theorem same (p : Built Q E a T d) : erase (built ext p) = erase p :=
  (transport ext p).property
end CST2.IssueMapPath
#print axioms CST2.IssueMapPath.last_same
#print axioms CST2.IssueMapPath.key
#print axioms CST2.IssueMapPath.same
