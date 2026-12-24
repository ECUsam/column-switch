import DeferredLog

/-! A single slot works for every continuation and every proposed
opening in the fibre. The witness is used only in the proof. -/
noncomputable section
open Finset Polynomial
open scoped Classical
namespace RationalSwitch.Wire.Deferred
open Compose
set_option maxHeartbeats 3400000
set_option maxRecDepth 7200
set_option exponentiation.threshold 2048
variable {B F K I O C Y : Type} [Field B] [Field K] {k l c : Bool}

variable [Field F] [Algebra B K] [Algebra F K] [Fintype F] [Fintype K]
    (d : HeadCode F K k l) (e : Layout K)
    {H R : Type} {A V : I → Type} {spec : Journal.Layout A} [DecidableEq I]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (v : Visible spec V) (f : Format V B F K k l c)
    (p : Joint.Program A H R) (books : Tape A → Book B F K I O C l c)

def Complete : Prop := ∀ w o, (books w).admitted o →
  Published v f (log v p w) ((books w).opening o) ((books w).key o)

variable (w : Tape A) (i : I)

theorem one_slot (h : Complete v f p books) (act : Active d e books w i) :
    ∃ u : Slot B F K k l c (A i),
    BoundAt d e (books ∘ branch w i) i u ∧
    (∀ y, i ∈ (Journal.log spec p (branch w i y)).keys) ∧
    (u.tag = some .head → ∀ y, (Journal.log spec p (branch w i y)).authorized i false) ∧
    (u.tag = some .tail → ∀ y, (Journal.log spec p (branch w i y)).authorized i true) := by
  obtain ⟨y,o,st,key,ac⟩ := act
  let b := books (branch w i y)
  have hy := h _ o ac.admitRaw
  have facts := seen v f _ _ p _ hy st
  dsimp only at facts
  rw [key] at facts
  obtain ⟨tag,mem,code,paid,_⟩ := facts
  let a := (f.kind i).attach (b.opening o)
  let _ := v.finite i
  let u := (slotOf d e a).pull (v.split i)
  have agreeTag : u.tag = (f.kind i).tag := by
    unfold u
    rw [Slot.pull_tag,slot_tag]
    unfold a
    cases f.kind i <;> rfl
  refine ⟨u,?_,Journal.reached_once spec p ⟨y,mem_filter.mpr
    ⟨List.mem_toFinset.mpr mem,code⟩⟩,?_,?_⟩
  · intro x ox j addr ax
    have hx := h _ ox ax.admitRaw
    change (books (branch w i x)).key ox j = i at addr
    have tg := (hx.2 j).1
    rw [addr] at tg
    have eq : j = st := Option.some.inj (tg.symm.trans tag)
    subst j
    refine ⟨agreeTag.trans tag,?_⟩
    exact (Slot.pull_agree d e (v.split i) (slotOf d e a) _ x).mpr
      (checked_header d e _ _ a (recover_log v f p w i hx hy st addr key))
  · intro gt
    have eq : st = .head := Option.some.inj ((agreeTag.trans tag).symm.trans gt)
    subst st
    exact Journal.paid_once spec p ⟨y,paid⟩
  · intro gt
    have eq : st = .tail := Option.some.inj ((agreeTag.trans tag).symm.trans gt)
    subst st
    exact Journal.paid_once spec p ⟨y,paid⟩

variable [Fintype B] (stop : Tape A → I → Prop)

theorem evidence (hb : (Fintype.card B : ℚ) = Numeric.prime k)
    (hl : Complete v f p books) :
    (simulation d e spec p books stop).Evidence k l c := by
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · intro w
    change (Head.T l : ℚ) = Numeric.threshold l
    cases l <;> decide +kernel
  intro z j
  let b := books ∘ branch z j
  let t := stop ∘ branch z j
  let h := Journal.log spec p ∘ branch z j
  change Head.Evidence k l c (runs d e b t) h j ∨ Stream.Evidence k l c (runs d e b t) h j
  by_cases act : Active d e books z j
  · obtain ⟨u,bound,seen,hp,tp⟩ := one_slot d e v f p books z j hl act
    cases u with
    | unused =>
      obtain ⟨y,o,st,key,ok⟩ := act
      exact False.elim (bound y o st key ok).2
    | anchor a r => exact .inl (anchorRead d e b j t h a r bound seen)
    | projection a r m => exact projectRead d e b j t h a r m bound seen
    | multiplier a r => exact .inr (multiplierRead d e b j t h a r bound seen hb)
    | head a r => exact .inr (headRead d e b j t h a r bound (hp rfl))
    | tail a r => exact .inr (tailRead d e b j t h a r bound (tp rfl))
    | link a r => exact .inr (linkRead d e b j t h a r bound seen)
    | first i a r => exact .inr (firstRead d e b j t h i a r bound seen)
    | last i a r => exact .inr (lastRead d e b j t h i a r bound seen)
  · right
    apply Stream.Evidence.idle
    rintro y ⟨o,st,key,ok,_⟩
    exact act ⟨y,o,st,key,ok⟩

end RationalSwitch.Wire.Deferred
