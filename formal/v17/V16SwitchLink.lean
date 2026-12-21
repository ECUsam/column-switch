import V16SwitchSheet

/-! Split the actual parent functional along the two children of a
Link. Neither a separate basis assumption nor another list estimate
is needed at subsequent folds. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.V16Switch
open ReplyModel ActualPoints ReverseFold ReverseThree FoldStage FoldMaps
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

variable {E V W U B : Type} [Field E]
    [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W]
    [AddCommGroup U] [Module E U] [AddCommGroup B] [Module E B]
    {n Z T L : ℕ} {f : Step E (Fin n) V U} {g : Step E (Fin n) W B}

def dual (j : (W × W) ≃ₗ[E] V) : (V →ₗ[E] E) ≃ₗ[E] Pair E W where
  toFun h := ((h.comp j.toLinearMap).comp (LinearMap.inl E W W),
              (h.comp j.toLinearMap).comp (LinearMap.inr E W W))
  invFun h := (h.1.coprod h.2).comp j.symm.toLinearMap
  left_inv h := by
    ext x
    obtain ⟨⟨a,b⟩,rfl⟩ := j.surjective x
    simp
  right_inv h := by
    apply Prod.ext <;> ext x <;> simp
  map_add' _ _ := by apply Prod.ext <;> ext <;> rfl
  map_smul' _ _ := by apply Prod.ext <;> ext <;> rfl

def push (j : (W × W) ≃ₗ[E] V) (t : E) : Pack E V →ₗ[E] Pack E W :=
  ((dual j).toLinearMap.comp ((mix t _).comp (LinearMap.fst E (Pair E V) E))).prod 0

variable (l : Link f g)

theorem transmit : (g.a,g.b) =
    dual l.join (mix f.t _ (f.a,f.b) + lock f.t _ (f.h,f.k)) := by
  apply Prod.ext
  · ext x
    have h := l.weight (x,0)
    rw [old,map_zero,add_zero] at h
    exact h.symm
  · ext x
    have h := l.weight (0,x)
    rw [old,map_zero,zero_add] at h
    exact h.symm

include l in
theorem descend [Fintype V] [Fintype W]
    (h : ListBound (fun i => (f.D i).prodMap (f.D i)) f.mask T L) :
    ListBound (fun i => (g.D i).prodMap (g.D i)) g.mask T L := by
  intro y
  refine le_trans ?_ (FoldStage.diagonal h (l.pack ∘ y))
  apply card_le_card_of_injOn l.join
  · intro x hx
    refine mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.trans (card_le_card ?_)⟩
    intro i hi
    simp only [mem_filter,mem_univ,true_and] at hi ⊢
    rw [l.mask,l.code]
    exact ⟨hi.1,congrArg l.pack hi.2⟩
  · exact l.join.injective.injOn

def combine (x y : Fin n → U) (t : E) (p : Fin n) :=
  l.pack.symm ((1-t) • x p + t • y p)

theorem combine_at : combine l f.f f.g f.t = fun p => (g.f p,g.g p) := by
  funext i
  rw [combine,l.leaf,LinearEquiv.symm_apply_apply]

theorem split_step {x : Pack E W} {z : Pair E W}
    (hz : (g.a,g.b) = x.1 + z) :
    g.a = left false x (slope E _ z) ∧ g.b = right false x (slope E _ z) := by
  have h := halves x z.1 z.2
  exact ⟨(congrArg Prod.fst hz).trans h.1.symm,(congrArg Prod.snd hz).trans h.2.symm⟩

end CST2.V16Switch
#print axioms CST2.V16Switch.transmit
#print axioms CST2.V16Switch.descend
#print axioms CST2.V16Switch.split_step
