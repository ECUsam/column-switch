import StreamGroup

/-! A protocol-key assignment fixes every rate block, including the
ones queried only on an alternative path. Compare the joint row and
edge counts conditional on this assignment. Matching spare randomness
is allowed to depend on the assignment but cannot change any rate. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.KeyRefine
open ConcreteTrace WorkNumbers FramedKey PermPath LedgerView CheckedLog RawProfile
open StreamFramed FramedProfile FramedLayout StreamGroup
set_option maxHeartbeats 3800000
set_option maxRecDepth 7800

variable {J S B H P U Z : Type} [DecidableEq J] {Y T : J → Type}
    {t : ℕ} {r : Profile} {M : FreshOrder.Machine Y H} {s : H} {D : GatePath.Codec P Y}
    [∀ j, Fintype (Y j)] [Fintype J] [∀ j, Fintype (T j)] [Fintype Z]
    (A : Ledger M s D r t S B) {c : Experiment S B U} (law : Sampled A.l t c)
    (group : Address A.l t → J) (read : ∀ j, Y j ≃ (Cell group j → PadKey.Block) × T j)

def Joint (Z : Type) [Fintype Z] :=
  ∀ (v : Address A.l t → PadKey.Block) a,
    Fintype.card {x : ∀ j, T j // logRows A ((StreamGroup.pack group read).symm (v,x)) = a} =
    Fintype.card {y : Spare A.l t law.n //
      sampleRows A law (StreamGlobal.factor.symm (v,y)) = a} * Fintype.card Z

def Matches (ctx : executions Y → U) (layout : Layout A ctx law) :=
  ∀ w i, ((layout.pick w).1 i).1 = (read (group i) (w (group i))).1 ⟨i,rfl⟩

theorem refineKeys (h : Joint A law group read Z) :
    ∃ ctx : executions Y → U, ∃ layout : Layout A ctx law, Matches A law group read ctx layout := by
  have h₁ := fun v => align (Z:=Z)
    (fun x => logRows A ((StreamGroup.pack group read).symm (v,x)))
    (fun y => sampleRows A law (StreamGlobal.factor.symm (v,y))) (h v)
  choose aux yes using h₁
  let e := arrange group read aux
  have eq (w : executions Y) : logRows A w = sampleRows A law (project e w) := by
    have hw := yes ((StreamGroup.pack group read) w).1 ((StreamGroup.pack group read) w).2
    rw [Prod.mk.eta,Equiv.symm_apply_apply] at hw
    exact hw
  exact ⟨_,decoded A law e (fun w => congrArg Prod.fst (eq w))
    (fun w => congrArg Prod.snd (eq w)),atAddress group read aux⟩

omit [∀ j, Fintype (T j)] in
theorem issued {ctx : executions Y → U} {layout : Layout A ctx law}
    (h : Matches A law group read ctx layout)
    (w : executions Y) (k : Key) (j : ℕ) (z : PadKey.Block × Capacity)
    (tr : PermLog.Trace xorRate (A.graph w) z (PadKey.reversePath A.l (k,j))) :
    ∃ he : (PadKey.reversePath A.l (k,j)).length ≤ t,
      let i : Address A.l t := ⟨(k,j),he⟩
      z.1 = (read (group i) (w (group i))).1 ⟨i,rfl⟩ := by
  obtain ⟨he,e⟩ := reads A ctx law layout w k j z tr
  exact ⟨he,e.trans (h w _)⟩

end CST2.KeyRefine
#print axioms CST2.KeyRefine.refineKeys
#print axioms CST2.KeyRefine.issued
