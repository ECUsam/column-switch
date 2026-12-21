import EdgeRoute

/-! A single local ledger charge for a union over accepted openings.
At the anchor slot only the enumerated visible table and thresholds are
fixed. At the projection slot the declarations are fixed too. Answers,
later messages and the tail program may depend on the draw. -/
open scoped Classical
noncomputable section
namespace CST2.SharedHead
open Tensor Coordinates CST2.Bind Head PathOpening WorkNumbers ProtocolCharge EdgeRoute
set_option maxHeartbeats 3300000
set_option maxRecDepth 7200

variable {F K C : Type} [Field F] [Field K] [Algebra F K]
  [Fintype F] [Fintype K] [Fintype C] {a b t : ℕ} (o o' : Transcript F K C a b)

structure Same : Prop where
  visible : o.visible = o'.visible
  rows : HEq o.D o'.D
  values : HEq o.Y o'.Y
  threshold : o.T = o'.T
  cutoff : o.m = o'.m

omit [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K] [Fintype C] in
theorem transport {m n : ℕ} {D : Fin m → Word Bool b → F} {Y : Fin m → Word Bool a → F}
    {D' : Fin n → Word Bool b → F} {Y' : Fin n → Word Bool a → F}
    (P : (j : ℕ) → (Fin j → Word Bool b → F) → (Fin j → Word Bool a → F) → Prop)
    (h : m = n) (hd : HEq D D') (hy : HEq Y Y') :
    P m D Y ↔ P n D' Y' := by
  subst n
  rw [eq_of_heq hd,eq_of_heq hy]

def selected (u v i : Fin t) : Prop :=
  u ≠ v ∧ ∃ rest : Route t (PathEvents.events o.tail),
    first (start o u v rest) i ∧ ¬first rest i

variable {J : Type} [DecidableEq J] {B : J → Type} [∀ i, Fintype (B i)]
  (A : (∀ i, B i) → Prop) (k : J) (w : ∀ i, B i) (r : Profile)

theorem anchor (e : B k ≃ (Word K a × Word K b)) (h : HeadFees.Fits o r) (hl : setupOK o)
    (he : ∀ y, A (Function.update w k y) → ∃ o' : Transcript F K C a b,
      Same o o' ∧ o'.z = e y ∧ ∃ u v : Fin t, selected o' u v u) :
    FreshLedger.paid A (beta r) k w := by
  obtain ⟨_,_,_,_,_,_,hp,_⟩ := HeadFees.bounds o r h
  refine EndFees.pay A k w e (HeadFees.anchor o r h hl) hp ?_
  intro y hy
  obtain ⟨o',hs,hz,u,v,hne,rest,hi,hno⟩ := he y hy
  have hc := EdgeRoute.next (¬Valid K o'.D o'.Y o'.T o'.m o'.z) u
    (push (o'.w ∈ sampleFailures o'.D o'.Y o'.T o'.q₀ o'.q) v rest) u
  rw [EdgeRoute.next (o'.w ∈ sampleFailures o'.D o'.Y o'.T o'.q₀ o'.q) v rest] at hc
  change ¬Valid K o.D o.Y o.T o.m (e y)
  rw [hs.threshold,hs.cutoff,← hz]
  apply (transport (fun _ D Y => ¬Valid K D Y o'.T o'.m o'.z)
    hs.visible hs.rows hs.values).mpr
  rcases hc.mp hi with ⟨_,hx⟩|⟨_,⟨hx,_⟩|⟨_,hx⟩⟩
  · exact hx
  · exact (hne hx.symm).elim
  · exact (hno hx).elim

theorem projection (e : B k ≃ Draw K C a) (h : HeadFees.Fits o r) (hl : setupOK o)
    (hz : Valid K o.D o.Y o.T o.m o.z) (hq : o.q o.star = query F (chi b o.z.2) o.val)
    (he : ∀ y, A (Function.update w k y) → ∃ o' : Transcript F K C a b,
      Same o o' ∧ o'.q₀ = o.q₀ ∧ o'.q = o.q ∧ o'.w = e y ∧ ∃ u v : Fin t, selected o' u v v) :
    FreshLedger.paid A (beta r) k w := by
  obtain ⟨_,_,_,_,_,_,_,hp⟩ := HeadFees.bounds o r h
  refine EndFees.pay A k w e (HeadFees.projection o r h hl hz hq) hp ?_
  intro y hy
  obtain ⟨o',hs,h₀,hq',hw,u,v,hne,rest,hi,hno⟩ := he y hy
  have hc := EdgeRoute.next (¬Valid K o'.D o'.Y o'.T o'.m o'.z) u
    (push (o'.w ∈ sampleFailures o'.D o'.Y o'.T o'.q₀ o'.q) v rest) v
  rw [EdgeRoute.next (o'.w ∈ sampleFailures o'.D o'.Y o'.T o'.q₀ o'.q) v rest] at hc
  change e y ∈ sampleFailures o.D o.Y o.T o.q₀ o.q
  rw [hs.threshold,← hw,← h₀,← hq']
  apply (transport (fun _ D Y => o'.w ∈ sampleFailures D Y o'.T o'.q₀ o'.q)
    hs.visible hs.rows hs.values).mpr
  rcases hc.mp hi with ⟨hx,_⟩|⟨_,⟨_,hx⟩|⟨_,hx⟩⟩
  · exact (hne hx).elim
  · exact hx
  · exact (hno hx).elim

end CST2.SharedHead
#print axioms CST2.SharedHead.transport
#print axioms CST2.SharedHead.anchor
#print axioms CST2.SharedHead.projection
