import PrefixGraph

/-!
The same adaptive policy runs against the actual permutation and a
stateful simulator. An answer can determine any subsequent query. A
policy may depend on all coins other than the independent permutation.
These shared coins can include the entire compression oracle.
-/
open Finset
open scoped Classical
noncomputable section
namespace RationalSwitch.Prefix
open Joint Compose

inductive Policy (I T : Type) where
  | done (result : T)
  | ask (i : I) (inverse : Bool) (x : Point) (next : Point → Policy I T)

variable {I T : Type}

def actual (π : World) : Policy I T → T
  | .done t => t
  | .ask _ d x next => actual π (next (orient d π x))

def charged (g : Graph) (d : Bool) (x : Point) : Prop :=
  d = true ∨ x.2 ∈ (Frontier.scan (0 : Cap) g).reachable

def step (g : Graph) (d : Bool) (x : Point) (v : Coins) : Point :=
  if bound : g.length < 2^128 then
    if charged g d x then draw (available g d) (blocked g) (v ⟨g.length,bound⟩)
    else spare (available g d) (v ⟨g.length,bound⟩)
  else default

def simulate (v : Coins) (g : Graph) : Policy I T → T × List I
  | .done t => (t,[])
  | .ask i d x next =>
    if fresh : freeQuery (edges g d) x then
      let y := step g d x v
      let r := simulate v (direction d (x,y) :: g) (next y)
      (r.1, i :: r.2)
    else simulate v g (next (cached fresh))

def Fits (l : History I) (n : ℕ) : List I → Prop
  | [] => True
  | i :: rest => i ∈ l.perm ∧ l.earlier l.perm i = (n : ℚ) ∧ Fits l (n+1) rest

variable {Ω Z O C X M : Type} {A : I → Type}

abbrev Receipt (O C X M : Type) := Transcript O C X M

def Finish (s : Simulation A O C X M) (w : Tape A) (out : Receipt O C X M) : Prop :=
  (s.run w).stopped ∨ out = (s.run w).toTranscript

def Observes (s : Simulation A O C X M) (real : Ω → Receipt O C X M)
    (trueView : Ω ≃ World × Z) (simView : Tape A ≃ Z × Coins)
    (l : Finset Ω) (u : Finset (Tape A)) (g : Graph)
    (p : Policy I (Receipt O C X M)) : Prop :=
  (∀ a ∈ l, real a = actual (trueView a).1 p) ∧
  (∀ w ∈ u,
    Finish s w (simulate (simView w).2 g p).1 ∧
    Fits (s.log w) g.length (simulate (simView w).2 g p).2)

variable {s : Simulation A O C X M} {real : Ω → Receipt O C X M}
    {trueView : Ω ≃ World × Z} {simView : Tape A ≃ Z × Coins}
    {l : Finset Ω} {u : Finset (Tape A)} {g : Graph} {z : Z}
    {d : Bool} {i : I} {x : Point} {next : Point → Policy I (Receipt O C X M)}

theorem Observes.repeated (o : Observes s real trueView simView l u g (.ask i d x next))
    (fixed : Fixed trueView z g l) (seen : ¬ freeQuery (edges g d) x) :
    Observes s real trueView simView l u g (next (cached seen)) := by
  refine ⟨?_,?_⟩
  · intro a ha
    rw [o.1 a ha, actual, fixed.cached_eq seen ha]
  · intro w hw
    simpa only [simulate, dite_eq_right seen] using o.2 w hw

theorem Observes.record (o : Observes s real trueView simView l u g (.ask i d x next))
    (fresh : freeQuery (edges g d) x) (w : Tape A) (hw : w ∈ u) :
    i ∈ (s.log w).perm ∧ (s.log w).earlier (s.log w).perm i = (g.length : ℚ) := by
  have hw' := (o.2 w hw).2
  simp only [simulate, dite_eq_left fresh, Fits] at hw'
  exact ⟨hw'.1,hw'.2.1⟩

theorem Observes.more (o : Observes s real trueView simView l u g (.ask i d x next))
    (fresh : freeQuery (edges g d) x) (y : Point) :
    Observes s real trueView simView
      (fibre l (expose trueView z g d x fresh).answer y)
      (fibre u (fun w => step g d x (simView w).2) y)
      (direction d (x,y) :: g) (next y) := by
  constructor
  · intro a ha
    obtain ⟨prior,eq⟩ := fibre_member.mp ha
    change orient d (trueView a).1 x = y at eq
    rw [o.1 a prior, actual, eq]
  · intro w hw
    obtain ⟨prior,eq⟩ := fibre_member.mp hw
    have H := o.2 w prior
    simp only [simulate, dite_eq_left fresh, eq, Fits] at H
    exact ⟨H.1,H.2.2.2⟩

end RationalSwitch.Prefix
