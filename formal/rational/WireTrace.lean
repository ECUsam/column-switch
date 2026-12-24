import WireBatch
import WireTensor
import ComposeDirect

/-! A book lists the publicly identified commitments and all attempted
openings. Raw admission (including parsing and authentication) is kept
separate from the arithmetic checks computed below. -/
noncomputable section
open Finset CST2.Tensor ColumnSwitch Polynomial
open scoped Classical
namespace RationalSwitch.Wire
open Compose Numeric
set_option maxHeartbeats 2800000
set_option maxRecDepth 6600
variable {B F K I O C : Type} [Field B] [Field F] [Field K] [Algebra B K] [Algebra F K]
  [Fintype F] [Fintype K] {k l c : Bool} (d : HeadCode F K k l) (e : Layout K)

abbrev Back (c : Bool) := Indices (points c) (tailDraws c)

structure Sheet (B F K : Type) [Field B] [Field K] (l c : Bool) where
  page : Page F l
  form : Form K
  sample : Sample K
  first : First B c
  draw : Test l
  η : Weight K l
  early : Rounds K 9
  h : K[X]
  low : h.natDegree < 32
  ζ : K
  L : Fin 96 → K[X]
  g : K[X]
  lateDraw : Back c
  late : Rounds K 5

structure Book (B F K I O C : Type) [Field B] [Field K] (l c : Bool) where
  page : C → Page F l
  anchor : C → Pair K
  values : C → K × K
  root : O → C
  key : O → Stage → I
  opening : O → Sheet B F K l c
  admitted : O → Prop

variable (s : Sheet B F K l c)

def vector := input e s.first ∘ e.order.symm
def initial : State K (Fin 32) 9 :=
  ⟨W d s.form s.sample s.draw s.η ∘ e.order, input e s.first,
    V s.page s.form s.sample s.draw s.η⟩

def mid := finish (initial d e s) s.early
def before := pre e s.first s.early s.h s.low
def second : Second B K c := ⟨before e s, s.ζ, s.L, s.g⟩

def finalState : State K Unit 5 :=
  ⟨fun j => (mid d e s).w ((), e.digit.symm j.1),
   fun j => s.h.coeff (e.digit.symm j.1).val, (mid d e s).v⟩

def terminal :=
  let z := finish (finalState d e s) s.late
  z.v = z.w ((),()) * z.x ((),())

def reader : Candidate F K := vec (vector e s)
def parentMatrix := extract d s.page s.sample (reader e s)
def indices := exactSet d s.page s.sample (reader e s)
def errorValue := defect d s.form s.sample (reader e s)
def coefficient (i : Fin (headLen l)) := diff d s.page s.sample (reader e s) i
def tailOK := ∀ j, s.lateDraw j ∈ (second e s).joint

variable (b : Book B F K I O C l c) (stop : I → Prop)

structure Accept (o : O) : Prop where
  admitRaw : b.admitted o
  table : (b.opening o).page = b.page (b.root o)
  anchor : (b.opening o).form.z = b.anchor (b.root o)
  checked : front d (b.opening o).form (b.values (b.root o))
  opened : ∀ j, (b.opening o).draw j ∈ (b.opening o).page.present
  link : (second e (b.opening o)).checked
  tail : tailOK e (b.opening o)
  endCheck : terminal d e (b.opening o)

def trace : Trace I O C (Matrix F) (Message K) where
  accepted := Accept d e b
  root := b.root
  candidate r := owners d (b.page r) (b.anchor r) (b.values r)
  extracted o := parentMatrix d e (b.opening o)
  unpack := raw d
  explains o := Wire.explains (b.opening o).form
  stop := stop
  key := b.key
  tested o _ := Accept d e b o
  anchorValid o := good d (b.opening o).page (b.opening o).form.z
  A := 1024 + 3 * degree c
  T := Head.T l
  firstSupport o := (b.opening o).first.S.image Fin.val
  jointSupport o := (second e (b.opening o)).joint.image Fin.val
  tailHits o := tailOK e (b.opening o)
  represented o := (b.opening o).first.rational
  linked o := (before e (b.opening o)).linked
  lastClaim o := claim (finalState d e (b.opening o)) (b.opening o).late
  firstClaim o := claim (initial d e (b.opening o)) (b.opening o).early
  sampledEquation o := errorValue d e (b.opening o) +
    ∑ j, (b.opening o).η j * coefficient d e (b.opening o) ((b.opening o).draw j) = 0
  exactHead o := (indices d e (b.opening o)).image Fin.val
  headHits o := ∀ j, (b.opening o).draw j ∈ indices d e (b.opening o)
  target o := errorValue d e (b.opening o) = 0
  lifted o := Head.T l ≤ (CST2.supp (sub d (b.opening o).page)
    (b.opening o).page.cols (parentMatrix d e (b.opening o))).card ∧
    exactRead d (b.opening o).page (b.opening o).form (b.opening o).sample (reader e (b.opening o))
  contractions o := contract d (b.opening o).form (parentMatrix d e (b.opening o))

end RationalSwitch.Wire

