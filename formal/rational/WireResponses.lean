import WireSlot

/-! At the first multiplier read the reply can be any continuation of
the fresh draw. At the linkage read only the earlier polynomial and
its readout are fixed. The second response and its joint support are
recovered from the particular accepted opening witnessing a fault. -/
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

variable [Fintype B] in
theorem multiplierRead (v : Y ≃ Z × Draws B c) (p : TailPage B c)
    (bound : BoundAt d e books i (.multiplier v p)) (seen : ∀ y, i ∈ (logs y).keys)
    (hb : (Fintype.card B : ℚ) = prime k) :
    Stream.Evidence k l c (runs d e books stop) logs i := by
  have one := fixedAt d e books i _ stop bound (st := .multiplier) rfl
  refine .power (F := B) (Z := Z) one seen
    ⟨hb, v, fun _ => p.atPoint, fun _ => p.distinct, fun _ => p.U, fun _ => p.domain,
     fun y o => ((books y).opening o).first.reply, ?_⟩
  intro z ω o y S key ht
  have a : ((books y).opening o).first.page = p ∧
      ((books y).opening o).first.coins = (v y).2 := (bound y o .multiplier key ht).2
  have coins : ((books y).opening o).first.coins = ω := by
    rw [a.2]
    exact congrArg Prod.snd (v.apply_symm_apply (z,ω))
  have support : ((books y).opening o).first.S = S := by
    rw [First.S, a.1, coins]
  refine ⟨congrArg (Finset.image Fin.val) support, ?_⟩
  change ((books y).opening o).first.rational ↔ _
  rw [First.rational, a.1, support]

theorem linkRead (v : Y ≃ Z × Point k K) (p : BeforeLink B K c)
    (bound : BoundAt d e books i (.link v p)) (seen : ∀ y, i ∈ (logs y).keys) :
    Stream.Evidence k l c (runs d e books stop) logs i := by
  have one := fixedAt d e books i _ stop bound (st := .link) rfl
  refine .linkage one seen v (fun _ => p.readout) Subtype.val Subtype.val_injective
    (Prefix.degree_size d.card d.tower) ?_
  intro z x bad
  obtain ⟨o,key,ht,hr,hl,hne⟩ := testedFault one bad
  let y := v.symm (z,x)
  let s := (books y).opening o
  have a : before e s = p ∧ s.ζ = (v y).2.val := (bound y o .link key ht).2
  have point : s.ζ = x.val := by
    rw [a.2]
    exact congrArg (fun t => t.2.val) (v.apply_symm_apply (z,x))
  rw [← a.1, ← point]
  exact (second e s).separates (Accept.link ht) hr hl hne

end RationalSwitch.Wire
