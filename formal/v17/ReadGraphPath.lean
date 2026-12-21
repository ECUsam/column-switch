import PermPath

/-! Recover a sponge endpoint from the graph alone. At a missing or
ambiguous input the lookup fails. The only list inspected by a
successful lookup is a singleton, so there is no ordering condition
on the graph. Paths are stored last-block first. -/
open Finset
noncomputable section
namespace CST2.ReadGraphPath
open PermLog PermPath PadKey
set_option maxHeartbeats 1600000
set_option maxRecDepth 4400

abbrev Point := Block × Capacity

def row (G : Graph) (x : Point) := G.filter fun e => e.1 = x

def lookup (G : Graph) (x : Point) : Option Point :=
  if (row G x).card = 1 then (row G x).toList.head?.map Prod.snd else none

theorem single {G : Graph} {x y : Point} :
    lookup G x = some y ↔ row G x = {(x,y)} := by
  constructor
  · intro h
    unfold lookup at h
    split at h
    · rename_i hc
      obtain ⟨⟨a,b⟩,he⟩ := card_eq_one.mp hc
      have hr : (a,b) ∈ row G x := by rw [he]; exact mem_singleton_self _
      have eq : a = x := (mem_filter.mp hr).2
      have hy : b = y := by simpa [he] using h
      rw [eq,hy] at he
      exact he
    · contradiction
  · intro h
    simp [lookup,h]

theorem edge {G : Graph} {x y : Point} (h : lookup G x = some y) : (x,y) ∈ G := by
  have hr : (x,y) ∈ row G x := by rw [single.mp h]; exact mem_singleton_self _
  exact (mem_filter.mp hr).1

def Functional (G : Graph) : Prop :=
  ∀ x y z, (x,y) ∈ G → (x,z) ∈ G → y = z

theorem functional {G : Graph} (hg : Good xorRate G) : Functional G :=
  fun _ _ _ hy hz => congrArg Prod.snd (hg.inputs hy hz rfl)

theorem found {G : Graph} {x y : Point} (hg : Functional G) (h : (x,y) ∈ G) :
    lookup G x = some y := by
  apply single.mpr
  ext ⟨a,b⟩
  constructor
  · intro he
    obtain ⟨he,e⟩ := mem_filter.mp he
    change a = x at e
    subst a
    exact mem_singleton.mpr (Prod.ext rfl (hg x b y he h))
  · intro he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (mem_singleton.mp he)
    exact mem_filter.mpr ⟨h,rfl⟩

def walk (G : Graph) : List Block → Option Point
  | [] => some (0,0)
  | b :: p => (walk G p).bind (fun z => lookup G (xorRate z.1 b,z.2))

theorem sound {G : Graph} {p : List Block} {z : Point}
    (h : walk G p = some z) : Trace xorRate G z p := by
  induction p generalizing z with
  | nil =>
    obtain rfl := Option.some.inj h
    exact .start
  | cons b p ih =>
    rw [walk] at h
    cases he : walk G p with
    | none => simp [he] at h
    | some y =>
      rw [he] at h
      exact Trace.step (ih he) (edge h)

theorem complete {G : Graph} {p : List Block} {z : Point}
    (hg : Functional G) (h : Trace xorRate G z p) : walk G p = some z := by
  induction h with
  | start => rfl
  | step _ he ih =>
    rw [walk,ih]
    exact found hg he

theorem stable {G H : Graph} (sub : G ⊆ H) (hh : Functional H)
    {p : List Block} {z : Point} (h : walk G p = some z) : walk H p = some z :=
  complete hh (mono xorRate sub (sound h))

end CST2.ReadGraphPath
#print axioms CST2.ReadGraphPath.single
#print axioms CST2.ReadGraphPath.edge
#print axioms CST2.ReadGraphPath.functional
#print axioms CST2.ReadGraphPath.found
#print axioms CST2.ReadGraphPath.sound
#print axioms CST2.ReadGraphPath.complete
#print axioms CST2.ReadGraphPath.stable
