import FoldStage

/-! Uniform recovery after a fixed reply. A single set of draws is
discarded for all possible folded messages. The endpoint equation is
only required at the point where the protocol uses it. -/
open Finset Polynomial
open scoped Classical
noncomputable section
namespace CST2.FoldRecovery
open FoldStage ReplyModel SingleReply

variable {E V U C : Type} [Field E] [AddCommGroup V] [Module E V]
  [AddCommGroup U] [Module E U] [Fintype V] [Fintype E] {n Z T L m R : ℕ}

/-- Outside the seed event the discarded fraction is at most b'_i.
This includes the two endpoints, all fitted exceptions, and all accidental
agreements with distinct parent polynomials. The last universal quantifier
on y allows its choice to depend on the fresh draw. -/
theorem recover (s : Table E V U C n Z T L R) (first : Bool) (S : ℕ → ℕ)
    (G : C → (Fin m → E) →ₗ[E] Pair E V) (x : C) (z : Fin R → E)
    (hok : z ∉ seeds s first S G x) (q : E[X]) (hq : legal first (s.a₀ x + s.A x z) q) :
    let a := s.a₀ x + s.A x z
    let h := G x (Eliminate.H m z)
    let w₀ := left first a h
    let w₁ := right first a h
    ∃ bad : Finset E, (bad.card : ℚ) / Fintype.card E ≤
        ((S (R+free first):ℚ) + 2 + L * (if first then 4 else 2)) / Fintype.card E ∧
      ∀ t ∉ bad, ∀ y : V,
        T ≤ (univ.filter fun i => Affine.hit Prod.fst Prod.snd s.D (s.F₀ x) (s.F₁ x)
          (s.present x) i (t,y)).card →
        q.eval t = Restore.claim w₀ w₁ (c₀ first h) (c₁ first h) t y →
        ∃ u ∈ Restore.parents s.D (s.F₀ x) (s.F₁ x) (s.present x) T,
          y = (1-t) • u.1 + t • u.2 ∧
          (∀ i, Affine.hit Prod.fst Prod.snd s.D (s.F₀ x) (s.F₁ x) (s.present x) i (t,y) ↔
            i ∈ s.present x ∧ s.D i u.1 = s.F₀ x i ∧ s.D i u.2 = s.F₁ x i) ∧
          q = LocalFold.reply w₀ w₁ (c₀ first h) (c₁ first h) u.1 u.2 ∧
          q.eval 0 + q.eval 1 = w₀ u.1 + w₁ u.2 ∧
          (first = true → w₀ u.1 + w₁ u.2 = a.2 ∧
            q.coeff 3 = h.1 (u.1 - u.2) + h.2 (u.2 - (2:E) • u.1)) := by
  intro a h w₀ w₁
  refine ⟨_, fresh s first S G x z hok q hq, ?_⟩
  intro t ht y hnear hfit
  obtain ⟨u,hu,hy,hs,he,hv,hc⟩ := Restore.restore ht hnear hfit
  refine ⟨u,hu,hy,hs,he,hv,?_⟩
  intro hf
  subst first
  change q.natDegree ≤ 4 ∧ q.eval 0 + q.eval 1 = a.2 at hq
  exact ⟨hv.symm.trans hq.2,hc⟩

end CST2.FoldRecovery
#print axioms CST2.FoldRecovery.recover
