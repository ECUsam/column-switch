import JointSpace

/-! A known equivalence of the spare coins preserves the rate tape
by construction. Use this same equivalence to obtain both the exact
conditional counts and the execution layout, with no choice of a new
matching of the fibers. -/
open scoped Classical
noncomputable section
namespace CST2.JointCount
open ConcreteTrace WorkNumbers FramedKey PermPath LedgerView CheckedLog RawProfile
open StreamFramed FramedProfile FramedLayout StreamGroup
set_option maxHeartbeats 3500000
set_option maxRecDepth 7800

def restrict {X Y R : Type} (e : X ≃ Y) (f : X → R) (g : Y → R)
    (same : ∀ x, f x = g (e x)) (a : R) :
    {x // f x = a} ≃ {y // g y = a} where
  toFun x := ⟨e x.val,(same x.val).symm.trans x.property⟩
  invFun y := ⟨e.symm y.val,by rw [same,Equiv.apply_symm_apply,y.property]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply _)
  right_inv y := Subtype.ext (e.apply_symm_apply _)

variable {J S B H P U : Type} [DecidableEq J] {Y T : J → Type}
    {t : ℕ} {r : Profile} {M : FreshOrder.Machine Y H} {s : H} {D : GatePath.Codec P Y}
    (A : Ledger M s D r t S B) {c : Experiment S B U} (law : Sampled A.l t c)
    (group : Address A.l t → J) (read : ∀ j, Y j ≃ (Cell group j → PadKey.Block) × T j)
    (e : (∀ j, T j) ≃ Spare A.l t law.n)
    (ok : ∀ v u, logRows A ((StreamGroup.pack group read).symm (v,u)) =
      sampleRows A law (StreamGlobal.factor.symm (v,e u)))

include ok in
theorem count [Fintype J] [∀ j, Fintype (T j)] : KeyRefine.Joint A law group read Unit := by
  intro v a
  rw [Fintype.card_unit,mul_one]
  exact Fintype.card_congr (restrict e
    (fun u => logRows A ((StreamGroup.pack group read).symm (v,u)))
    (fun y => sampleRows A law (StreamGlobal.factor.symm (v,y))) (ok v) a)

def aux {X Y : Type} (b : X ≃ Y) : X ≃ Y × Unit where
  toFun x := (b x,())
  invFun y := b.symm y.1
  left_inv x := b.symm_apply_apply x
  right_inv y := Prod.ext (b.apply_symm_apply y.1) (Subsingleton.elim ..)

def pick : executions Y → Sample A.l t law.n :=
  project (arrange group read (fun _ => aux e))

def ctx (w : executions Y) : U := (law.out (pick A law group read e w)).context

theorem packed (v : Address A.l t → PadKey.Block) (u : ∀ j, T j) :
    pick A law group read e ((StreamGroup.pack group read).symm (v,u)) =
      StreamGlobal.factor.symm (v,e u) := by
  change StreamGlobal.factor.symm
    (((StreamGroup.pack group read) ((StreamGroup.pack group read).symm (v,u))).1,
      e (((StreamGroup.pack group read) ((StreamGroup.pack group read).symm (v,u))).2)) = _
  rw [Equiv.apply_symm_apply]

include ok in
theorem rows (w : executions Y) :
    logRows A w = sampleRows A law (pick A law group read e w) := by
  obtain ⟨⟨v,u⟩,rfl⟩ := (StreamGroup.pack group read).symm.surjective w
  rw [packed]
  exact ok v u

variable [Fintype J] [∀ j, Fintype (Y j)]

def view : Layout A (ctx A law group read e) law :=
  decoded A law (arrange group read (fun _ => aux e))
    (fun w => congrArg Prod.fst (rows A law group read e ok w))
    (fun w => congrArg Prod.snd (rows A law group read e ok w))

theorem matched : KeyRefine.Matches A law group read (ctx A law group read e)
    (view A law group read e ok) :=
  atAddress group read (fun _ => aux e)

include ok in
theorem layout :
    ∃ context : executions Y → U, ∃ lyt : Layout A context law,
      KeyRefine.Matches A law group read context lyt :=
  ⟨ctx A law group read e,view A law group read e ok,matched A law group read e ok⟩

end CST2.JointCount
#print axioms CST2.JointCount.count
#print axioms CST2.JointCount.packed
#print axioms CST2.JointCount.rows
#print axioms CST2.JointCount.matched
#print axioms CST2.JointCount.layout
