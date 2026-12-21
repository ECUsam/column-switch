import FlowEmit
import FlowWrite
import FlowSupplyExact

/-! New records are built out of slips on the book at the point of
insertion. The format is unchanged. The bound is on the number of
actual steps, including pauses. No induction invariant is an input. -/
open scoped Classical
noncomputable section
namespace CST2.FlowInsert
open FlowSupplyLog FlowSupplyReplay FlowWrite WorkNumbers PhaseDeskRates
open TensorProfile GeneratedSetup FlowNeedBase
set_option maxHeartbeats 4800000
set_option maxRecDepth 18000

variable {F L H S B U J P A C R : Type} {a b p : ℕ} {u : Family}
    [Field F] [Fintype F] [Field L] [Algebra F L] [Fintype L] [Fintype C]
section Items
variable (d : OpeningFile.Format U A S B R F L C a b p u)

/-- An optional packet builder agrees with the actual decoder at
all seeds. In particular rejected records are permitted. -/
def Made (Q : Supply J) (i : A) : Prop :=
  ∀ x, ∃ o : Option (FlowEmit.Packet Q S B R F L C a b p u x),
    o.map FlowEmit.emit = d.unpack i x

def Inserted (prior : List A) (out : U) (Q : Supply J) : Prop :=
  ∀ i ∈ d.items out, i ∉ prior → Made d Q i

theorem reuse {prior : List A} {out : U} {Q : Supply J}
    (sub : d.items out ⊆ prior) : Inserted d prior out Q :=
  fun _ hi hn => (hn (sub hi)).elim

theorem write {prior : List A} {out : U} {Q : Supply J}
    {i : A} (sub : d.items out ⊆ i :: prior) (made : Made d Q i) :
    Inserted d prior out Q := by
  intro j hj new
  have eq := (List.mem_cons.mp (sub hj)).resolve_right new
  exact eq.symm ▸ made

theorem fresh {prior : List A} {out : U} {Q : Supply J}
    (built : Inserted d prior out Q) : Fresh d prior out Q := by
  intro i hi hn x v dec
  obtain ⟨pkt,eq⟩ := built i hi hn x
  rw [dec] at eq
  cases pkt with
  | none => contradiction
  | some w => exact FlowEmit.of_eq w (Option.some.inj eq)
end Items

variable [DecidableEq J] {Y : J → Type} {r : Profile} (M : FreshOrder.Machine Y H)
    (s : H) (f : H → U) (D : GatePath.Codec P Y) (rates : Rates D r)
    (hr : r ∈ profiles) (parser : Parser H D r)
    (d : OpeningFile.Format U A S B R F L C a b p u) (t : ℕ)
    (Q : Book Y H → Supply J)

/-- A hit can use only the saved answer. This check has no reference
to acceptance, probability, failed extraction or final execution. -/
structure Writes : Prop where
  initial : Inserted d [] (f s) (Q (empty Y H))
  put : ∀ n < t, ∀ h L, Reach M s n h L → ∀ k, M.pick h = some k → ∀ y : Y k,
    (L k = none ∨ ∃ first, L k = some (first,y)) →
    Inserted d (d.items (f h)) (f (M.step h k y))
      (Q (record L k h y))

variable (proofs : Writes M s f d t Q)
    (sound : ∀ L, Extends (Q L) (FlowSupply.fromBook D rates hr parser L))

omit [DecidableEq J] in
theorem transfer {prior : List A} {out : U} {q q' : Supply J}
    (ext : Extends q q') (made : Inserted d prior out q) : Fresh d prior out q' :=
  fun i hi hn x v dec => FlowNeed.mono ext (fresh d made i hi hn x v dec)

include proofs sound in
theorem stored {n h L} (path : Reach M s n h L) (le : n ≤ t) :
    Fresh d [] (f h) (FlowSupply.fromBook D rates hr parser L) := by
  induction path with
  | start => exact transfer d (sound _) proofs.initial
  | stop _ _ ih => exact ih (by omega)
  | @miss n h L k prev pick absent y ih =>
    exact carry d (FlowSupply.increase D rates hr parser (keeps L k h y))
      (ih (by omega)) (transfer d (sound _) (proofs.put n le h L prev k pick y (.inl absent)))
  | @hit n h L k h₀ y prev pick seen ih =>
    have add := proofs.put n le h L prev k pick y (.inr ⟨h₀,seen⟩)
    rw [revisit L k h y (by rw [seen];exact Option.some_ne_none _)] at add
    exact carry d (FlowNeedBase.refl _) (ih (by omega)) (transfer d (sound _) add)

include proofs sound in
theorem checked (w : ∀ j, Y j) :
    FlowLocal.Ready d (f (GateOrder.state M w t s)) (FlowSupply.supply M s w D rates hr parser t) :=
  ready d (stored M s f D rates hr parser d t Q proofs sound (reachable M s w t) le_rfl)

end CST2.FlowInsert
#print axioms CST2.FlowInsert.reuse
#print axioms CST2.FlowInsert.write
#print axioms CST2.FlowInsert.fresh
#print axioms CST2.FlowInsert.transfer
#print axioms CST2.FlowInsert.stored
#print axioms CST2.FlowInsert.checked
