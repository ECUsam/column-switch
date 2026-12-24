import WireGeometry
import WireResponses
import WireQueries
import WireRounds
import WireAddress

/-! All first-use laws for a single simulation. The inactive case
uses the absence of tested openings, never an assumption on fault mass. -/
noncomputable section
open Finset CST2.Tensor ColumnSwitch Polynomial
open scoped Classical
namespace RationalSwitch.Wire
open Compose Numeric
set_option maxHeartbeats 2800000
set_option maxRecDepth 6600
variable {B F K I O C : Type} [Field B] [Field F] [Field K] [Algebra B K] [Algebra F K]
  [Fintype F] [Fintype K] {k l c : Bool} (d : HeadCode F K k l) (e : Layout K)

variable {H R : Type} {A : I → Type} [DecidableEq I]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (spec : Journal.Layout A) (p : Joint.Program A H R)


variable (books : Tape A → Book B F K I O C l c) (stop : Tape A → I → Prop)

def simulation : Simulation A O C (Matrix F) (Message K) :=
  ⟨Journal.log spec p, runs d e books stop⟩

variable [Fintype B] (decode : Decoder A B F K k l c)

theorem reads (hb : (Fintype.card B : ℚ) = prime k)
    (hl : Logged d e spec p decode books) :
    (simulation d e spec p books stop).Evidence k l c := by
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · intro w
    change (Head.T l : ℚ) = threshold l
    cases l <;> decide +kernel
  intro w i
  let b := books ∘ branch w i
  let t := stop ∘ branch w i
  let h := Journal.log spec p ∘ branch w i
  change Head.Evidence k l c (runs d e b t) h i ∨ Stream.Evidence k l c (runs d e b t) h i
  by_cases act : Active d e books w i
  · obtain ⟨seen,hp,tp⟩ := authorize d e spec p decode books w i hl act
    have bound := bind d e spec p decode books w i hl
    generalize atRead p decode w i = slot at bound hp tp
    cases slot with
    | unused =>
      obtain ⟨y,o,st,key,ok⟩ := act
      exact False.elim (bound y o st key ok).2
    | anchor v u => exact .inl (anchorRead d e b i t h v u bound seen)
    | projection v u a => exact projectRead d e b i t h v u a bound seen
    | multiplier v u => exact .inr (multiplierRead d e b i t h v u bound seen hb)
    | head v u => exact .inr (headRead d e b i t h v u bound (hp rfl))
    | tail v u => exact .inr (tailRead d e b i t h v u bound (tp rfl))
    | link v u => exact .inr (linkRead d e b i t h v u bound seen)
    | first j v u => exact .inr (firstRead d e b i t h j v u bound seen)
    | last j v u => exact .inr (lastRead d e b i t h j v u bound seen)
  · right
    apply Stream.Evidence.idle
    rintro y ⟨o,st,key,ok,_⟩
    exact act ⟨y,o,st,key,ok⟩

end RationalSwitch.Wire

