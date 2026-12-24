import StreamKind
import DeferredLog

/-! Routing a fixed stage address to a complete word stream. The other
immutable address data are the canonical printed body, its predecessors,
and the deterministic interpolation map for G₂. This lemma uses no order
condition on the times at which these addresses are queried. -/
noncomputable section
open scoped Classical
open Polynomial
namespace RationalSwitch.Stream
open Compose Wire Wire.Deferred
set_option exponentiation.threshold 2048
set_option maxRecDepth 7100
set_option maxHeartbeats 3500000

variable {B F K I : Type} [Field B] [Field K] {k l c : Bool}

def Pad (B K : Type) [Field K] (k l c : Bool) (n : ℕ) : Option Stage → Type
  | none => Unit
  | some st => Aux n (Label B K k l c st)

abbrev At (B K : Type) [Field K] (k l c : Bool) (n : ℕ) (tag : Option Stage) :=
  Digest × Pad B K k l c n tag × Clock.Bank.High

def routed (e : Packing B K k) (l c : Bool) (n : ℕ) :
    (tag : Option Stage) → Kind B K k l c (At B K k l c n tag)
  | none => .unused
  | some st => kind e l c n st

theorem routed_tag (e : Packing B K k) (l c : Bool) (n : ℕ) (tag : Option Stage) :
    (routed e l c n tag).tag = tag := by
  cases tag with
  | none => rfl
  | some st => exact kind_tag e l c n st

/-- No label of a partially read stage is used here. The observation must
match an actual successful prefix. -/
def observed (e : Packing B K k) (n : ℕ) (s : Sheet B F K l c) :
    (tag : Option Stage) → At B K k l c n tag → Prop
  | none, _ => False
  | some st, w => ∃ xs ys zs a,
      List.ofFn (tape n (Label B K k l c st) w).1 = xs ++ zs ∧
      (readAt e l c n st).read xs = some (a,ys) ∧ matchesLabel k s st a

theorem observed_hit (e : Packing B K k) (n : ℕ) (s : Sheet B F K l c)
    (tag : Option Stage) (w : At B K k l c n tag)
    (h : observed e n s tag w) : Kind.hit s w (routed e l c n tag) := by
  cases tag with
  | none => exact False.elim h
  | some st =>
    obtain ⟨_,_,_,_,hw,r,matchs⟩ := h
    exact (kind_read e s n st w hw r).mpr matchs

abbrev Answers (B K : Type) [Field K] (k l c : Bool) (n : ℕ)
    (route : I → Option Stage) (i : I) := At B K k l c n (route i)

variable (e : Packing B K k) (n : ℕ) (route : I → Option Stage)
    (body : I → List (Sigma (Answers B K k l c n route)) → Sheet B F K l c)
    (parent : I → Stage → I) (coeff : Rounds K 9 → K → Fin 96 → K[X])

def format : Format (Answers B K k l c n route) B F K k l c where
  kind i := routed e l c n (route i)
  body := body
  parent := parent
  coeff := coeff

variable {A : I → Type} {spec : Journal.Layout A} [DecidableEq I]
    (v : Visible spec (Answers B K k l c n route))
    (xs : List (Sigma (Answers B K k l c n route))) (s : Sheet B F K l c) (keys : Stage → I)

/-- Given correct frame bodies, verified work receipts, and a successful
word read at each stage, the typed log records a published opening.
Neither a request-specific bijection nor a completed-label hypothesis
is needed from the caller. -/
theorem publish
    (link : s.L = coeff s.early s.ζ)
    (reads : ∀ st, let i := keys st
      route i = some st ∧ (spec.code i).isKey ∧ v.permit xs i st ∧
      (∃ y, Visible.answer i xs = some y ∧ observed e n s (route i) y) ∧
      printed s st = printed (body i (Visible.before i xs)) st ∧
      ∀ j, Deferred.number j < Deferred.number st → keys j = parent i j) :
    Published v (format e n route body parent coeff) xs s keys := by
  refine ⟨link,fun st => ?_⟩
  obtain ⟨tag,key,permit,⟨w,m,read⟩,shown,order⟩ := reads st
  exact ⟨(routed_tag e l c n _).trans tag,key,permit,
    ⟨w,m,observed_hit e n s _ w read⟩,shown,order⟩

end RationalSwitch.Stream