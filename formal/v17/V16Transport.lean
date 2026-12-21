import DualCharges

/-! Transport an adaptive audit to a bijectively reindexed uniform tape.
Both conditioning relations of a guessed receipt are transported. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.V16Transport
open Filtration DualDocket DualRegister DualCharges

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

variable {Ω Ω' : Type} (E : Ω ≃ Ω')

def pull (R : Setoid Ω') : Setoid Ω where
  r x y := R.r (E x) (E y)
  iseqv := ⟨fun x => R.refl' (E x),fun h => R.symm' h,fun h h' => R.trans' h h'⟩

variable [Fintype Ω] [Fintype Ω']

theorem map_fiber (R : Setoid Ω') (x : Ω) :
    (fiber (pull E R) x).map E.toEmbedding = fiber R (E x) := by
  ext y
  rw [mem_map,mem_fiber]
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact (mem_fiber (R := pull E R) (x := x) (y := z)).mp hz
  · intro hy
    refine ⟨E.symm y,mem_fiber.mpr ?_,E.apply_symm_apply y⟩
    change R.r (E x) (E (E.symm y))
    rwa [E.apply_symm_apply]

theorem avg_pull (R : Setoid Ω') (f : Ω' → ℚ) (x : Ω) :
    avg (pull E R) (fun y => f (E y)) x = avg R f (E x) := by
  rw [avg,avg,← map_fiber E R x,Finset.card_map,Finset.sum_map]
  rfl

theorem bound (R : Setoid Ω') (A : Ω' → Prop) (x : Ω) {q : ℚ}
    (h : avg R (ind A) (E x) ≤ q) :
    avg (pull E R) (ind (fun y => A (E y))) x ≤ q :=
  (avg_pull E R (ind A) x).le.trans h

theorem guess {R : Setoid Ω'} {A : Ω' → Prop} {x : Ω} {C : ℕ} {ξ : ℚ}
    (h : GateCharge.Guess R (E x) A C ξ) :
    GateCharge.Guess (pull E R) x (fun y => A (E y)) C ξ := by
  obtain ⟨S,v,d,hs,hfix,hv,hA,hh⟩ := h
  exact ⟨pull E S,fun y => v (E y),d,fun _ _ h' => hs h',
    fun y z => hfix (E y) (E z),bound E R (fun z => v z = d) x hv,
    fun y => hA (E y),fun y hy hd => bound E S A y (hh (E y) hy hd)⟩

variable {Spec F K : Type} [Field F] [Field K] [Fintype F] [Fintype K]
    [Algebra F K] {p t : ℕ} [CharP F p] {c : Config Spec F K p}
    {out : Ω' → Result c t} (a : Audit out)

def audit : Audit (fun w => out (E w)) where
  path w := a.path (E w)
  hist i := pull E (a.hist i)
  tariff w := a.tariff (E w)
  beforeGate i x y := a.beforeGate i (E x) (E y)
  beforeWork i x y := a.beforeWork i (E x) (E y)
  label i x hi d := bound E (a.hist i) (fun w => (a.path w).label i = d) x
    (a.label i (E x) hi d)
  low i x hi d := bound E (a.hist i) (fun w => ((a.path w).low i).val = d) x
    (a.low i (E x) hi d)
  inactive i x hi y := a.inactive i (E x) hi (E y)
  postKey i x hi := bound E (a.hist i) (event out i) x (a.postKey i (E x) hi)
  otherKey := by
    intro i x hi hn
    rcases a.otherKey i (E x) hi hn with ⟨e,he,h⟩|hg
    · exact .inl ⟨e,he,bound E (a.hist i) (event out i) x h⟩
    · exact .inr (guess E hg)

theorem audit_path : (audit E a).path = fun w => a.path (E w) := rfl

theorem audit_hist (i : Fin t) : (audit E a).hist i = pull E (a.hist i) := rfl

end CST2.V16Transport
