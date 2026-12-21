import ReverseFold

/-! Executing the three solves in reverse, including the shifted
challenge tests that are disabled after an earlier endpoint. -/
open Finset Polynomial
open scoped Classical
noncomputable section
namespace CST2.ReverseThree
open ReverseFold
set_option maxHeartbeats 1400000
variable {E I V W A U B C : Type} [Field E] [Fintype E] [Fintype I]
  [AddCommGroup V] [Module E V] [Fintype V]
  [AddCommGroup W] [Module E W] [Fintype W]
  [AddCommGroup A] [Module E A] [Fintype A]
  [AddCommGroup U] [Module E U] [AddCommGroup B] [Module E B]
  [AddCommGroup C] [Module E C]
  (s : Step E I V U) (r : Step E I W B) (p : Step E I A C)

/-- Structural equations for reblocking a leaf and splitting its weight.
These apply to arbitrary vectors, including those unrelated to a proof. -/
structure Link where
  join : (W × W) ≃ₗ[E] V
  pack : (B × B) ≃ₗ[E] U
  mask : s.mask = r.mask
  code : ∀ i x, s.D i (join x) = pack (r.D i x.1,r.D i x.2)
  leaf : ∀ i, (1-s.t) • s.f i + s.t • s.g i = pack (r.f i,r.g i)
  weight : ∀ x, ReverseFold.eval s (join x) = old r x

omit [Fintype E] [Fintype V] [Fintype W] in
theorem same (l : Link s r) (x : W × W) : seen s (l.join x) = rows r x := by
  ext i
  simp only [seen,rows,mem_filter,mem_univ,true_and,Affine.hit,l.mask,l.code,l.leaf,
    EmbeddingLike.apply_eq_iff_eq,Prod.mk.injEq]

def run (l : Link s r) (k : Link r p) (y : A) : Option (V × V) :=
  (solve p y).bind fun z => (solve r (k.join z)).bind fun w => solve s (l.join w)

def charged (T : ℕ) :=
  fault s T ∨ ((s.t ≠ 0 ∧ s.t ≠ 1) ∧ fault r T) ∨
    (((s.t ≠ 0 ∧ s.t ≠ 1) ∧ (r.t ≠ 0 ∧ r.t ≠ 1)) ∧ fault p T)

def accepts := r.q.eval 0 + r.q.eval 1 = s.q.eval s.t ∧
  p.q.eval 0 + p.q.eval 1 = r.q.eval r.t

theorem three (l : Link s r) (k : Link r p) {T Z : ℕ}
    (h₁ : RankFilter.Dist s.D Z) (h₂ : RankFilter.Dist r.D Z)
    (h₃ : RankFilter.Dist p.D Z) (hzt : Z < T)
    (ok : ¬charged s r p T) (acc : accepts s r p) (y : A) (hy : input p T y) :
    ∃ x, run s r p l k y = some x ∧ rows s x = seen p y ∧
      s.q.eval 0 + s.q.eval 1 = old s x ∧ s.q.coeff 3 = cubic s x ∧
      ∃ w z, l.join w = (1-s.t) • x.1 + s.t • x.2 ∧
        k.join z = (1-r.t) • w.1 + r.t • w.2 ∧ y = (1-p.t) • z.1 + p.t • z.2 ∧
        s.q = LocalFold.reply s.a s.b s.h s.k x.1 x.2 ∧
        r.q = LocalFold.reply r.a r.b r.h r.k w.1 w.2 ∧
        p.q = LocalFold.reply p.a p.b p.h p.k z.1 z.2 := by
  have hs : ¬fault s T := fun h => ok (.inl h)
  have hr : ¬fault r T := fun h => ok (.inr (.inl ⟨interior s hs,h⟩))
  have hp : ¬fault p T := fun h => ok (.inr (.inr ⟨⟨interior s hs,interior r hr⟩,h⟩))
  obtain ⟨z,hz,sz,ez,pz,vz,_⟩ := ReverseFold.lift p h₃ hzt hp y hy
  have a := (same r p k z).trans sz
  have hz' : input r T (k.join z) :=
    ⟨by rw [a]; exact hy.1,acc.2.symm.trans (vz.trans (k.weight z).symm)⟩
  obtain ⟨w,hw,sw,ew,pw,vw,_⟩ := ReverseFold.lift r h₂ hzt hr _ hz'
  have b := (same s r l w).trans (sw.trans a)
  have hw' : input s T (l.join w) :=
    ⟨by rw [b]; exact hy.1,acc.1.symm.trans (vw.trans (l.weight w).symm)⟩
  obtain ⟨x,hx,sx,ex,px,vx,cx⟩ := ReverseFold.lift s h₁ hzt hs _ hw'
  refine ⟨x,?_,sx.trans b,vx,cx,w,z,ex,ew,ez,px,pw,pz⟩
  simp only [run,hz,Option.bind_some,hw,hx]

end CST2.ReverseThree
#print axioms CST2.ReverseThree.same
#print axioms CST2.ReverseThree.three
