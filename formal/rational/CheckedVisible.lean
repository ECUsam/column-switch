import WireAddress

/-! Visible coordinates of an address. The unused part of a label
is retained for counting, but hidden from the transcript parser. -/
noncomputable section
open scoped Classical
namespace RationalSwitch.Wire
open Compose
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

variable {I : Type} {A V : I → Type} {spec : Journal.Layout A}

structure Visible (spec : Journal.Layout A) (V : I → Type) where
  rest : I → Type
  finite : ∀ i, Fintype (rest i)
  split : ∀ i, A i ≃ V i × rest i
  word : ∀ i, V i → Digest
  correct : ∀ i a, word i (split i a).1 = (spec.split i a).1

def Visible.read (v : Visible spec V) (i : I) (a : A i) := (v.split i a).1

def Visible.project (v : Visible spec V) (x : Sigma A) : Sigma V :=
  ⟨x.1,v.read x.1 x.2⟩

theorem Visible.project_trace (v : Visible spec V) (w : Tape A) (l : List I) :
    (Merkle.tracePrefix w l).map v.project =
      Merkle.tracePrefix (fun i => v.read i (w i)) l := by
  simp only [Merkle.tracePrefix, List.map_map]
  rfl

end RationalSwitch.Wire

