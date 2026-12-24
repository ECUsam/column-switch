import WireSlot

/-! The two geometric tests, applied to the very same registered
subtable and all accepted continuations at each address. -/
noncomputable section
open Finset CST2.Tensor ColumnSwitch Polynomial
open scoped Classical
namespace RationalSwitch.Wire
open Compose Numeric
set_option maxHeartbeats 2800000
set_option maxRecDepth 6600
variable {B F K I O C : Type} [Field B] [Field F] [Field K] [Algebra B K] [Algebra F K]
  [Fintype F] [Fintype K] {k l c : Bool} (d : HeadCode F K k l) (e : Layout K)

variable {Y : Type} (books : Y → Book B F K I O C l c)
    (i : I) (stop : Y → I → Prop) (logs : Y → History I) {Z : Type} [Fintype Z]

theorem anchorRead (v : Y ≃ Pair K × Z) (p : Page F l)
    (bound : BoundAt d e books i (.anchor v p)) (seen : ∀ y, i ∈ (logs y).keys) :
    Head.Evidence k l c (runs d e books stop) logs i := by
  have one := fixedAt d e books i _ stop bound (st := .anchor) rfl
  refine .anchors one seen (sub d p) p.cols (scalar d p) (size_page p) d.card d.tower v ?_
  intro y bad ok
  obtain ⟨o,key,ht,hf⟩ := testedFault one bad
  have ac : Accept d e (books y) o := ht
  obtain ⟨hp,hz⟩ := (bound y o .anchor key ht).2
  have valid : good d ((books y).opening o).page ((books y).opening o).form.z := by
    rw [hp,hz]
    exact ok
  rcases hf with no | no
  · exact no valid
  · apply no
    rw [ac.table, ac.anchor] at valid
    exact single d _ valid _

theorem projectRead (v : Y ≃ Sample K × Z) (p : Page F l) (a : Form K)
    (bound : BoundAt d e books i (.projection v p a)) (seen : ∀ y, i ∈ (logs y).keys) :
    Head.Evidence k l c (runs d e books stop) logs i ∨
    Stream.Evidence k l c (runs d e books stop) logs i := by
  have one := fixedAt d e books i _ stop bound (st := .projection) rfl
  by_cases hg : good d p a.z
  · left
    refine .project one seen (sub d p) p.cols (scalar d p) (size_page p) d.card d.tower
      a.z hg (empty F K) (qs d a) (a.rows 2) (a.rows 3) rfl rfl v ?_
    intro y bad
    obtain ⟨o,key,ht,_,large,target,no⟩ := testedFault one bad
    obtain ⟨hp,ha,hw⟩ := (bound y o .projection key ht).2
    by_contra notin
    rw [← hp,← ha,← hw] at notin
    exact no (lift d _ _ _ (reader e ((books y).opening o)) large target notin)
  · right
    apply Stream.Evidence.idle
    intro y bad
    obtain ⟨o,key,ht,ok,_⟩ := testedFault one bad
    obtain ⟨hp,ha,_⟩ := (bound y o .projection key ht).2
    apply hg
    rw [← hp,← ha]
    exact ok

end RationalSwitch.Wire

