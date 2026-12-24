import DeferredHeader

/-! Only absorbed messages are fixed by a key. The actual earlier
challenges are recovered from the *other* coordinates, in any order. -/
noncomputable section
open Finset Polynomial
open scoped Classical
namespace RationalSwitch.Wire.Deferred
open Compose
set_option maxHeartbeats 3400000
set_option maxRecDepth 7200
set_option exponentiation.threshold 2048
variable {B F K I O C Y : Type} [Field B] [Field K] {k l c : Bool}

variable (s p : Sheet B F K l c)

def PriorData (st : Stage) := ∀ j, number j < number st → sameDraw s p j

theorem reveal {X : Type} {P : Prop} [Decidable P] {x y : X}
    (h : (if P then some x else none) = (if P then some y else none)) (ok : P) :
    x = y := by simpa only [ite_eq_left ok,Option.some.injEq] using h

omit [Field K] in
theorem forms {a b : Form K} (z : a.z = b.z) (hs : a.s = b.s) (ht : a.t = b.t)
    (hu : a.u = b.u) (hr : a.rows = b.rows) (hv : a.value = b.value) : a = b := by
  cases a; cases b; simp_all

theorem replies {a b : First B c} (pg : a.page = b.page) (hc : a.coins = b.coins)
    (hr : a.reply = b.reply) : a = b := by cases a; cases b; simp_all

omit [Field K] in
theorem msgs {a b : Msg K} (ha : a.a = b.a) (hb : a.b = b.b) (hz : a.z = b.z) :
    a = b := by cases a; cases b; simp_all

theorem recover (makeL : Rounds K 9 → K → Fin 96 → K[X])
    (st : Stage) (hp : printed s st = printed p st) (past : PriorData s p st)
    (ls : s.L = makeL s.early s.ζ) (lp : p.L = makeL p.early p.ζ)
    (u : Kind B K k l c Y) (y : Y) (tag : u.tag = some st) (hit : Kind.hit s y u) :
    headerOK s y (Kind.attach p u) := by
  simp only [printed,Prod.mk.injEq] at hp
  obtain ⟨pg,row,tail,reply,early,h,g,late⟩ := hp
  have form (ge : 1 ≤ number st) : s.form = p.form := by
    have z : s.form.z = p.form.z := past .anchor ge
    have hr := reveal row ge
    simp only [Prod.mk.injEq] at hr
    exact forms z hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2
  have start (ge : 3 ≤ number st) :
      s.page = p.page ∧ s.form = p.form ∧ s.sample = p.sample ∧ s.first = p.first := by
    have coins : s.first.coins = p.first.coins := past .multiplier ge
    exact ⟨pg,form (by omega),past .projection (by change 1 < number st; omega),
      replies (reveal tail (by omega)) coins (reveal reply ge)⟩
  have init (ge : 4 ≤ number st) : SameStart s p := by
    obtain ⟨a,b,d,f⟩ := start (by omega)
    exact ⟨a,b,d,f,past .head ge⟩
  have ep (j : Fin 9) (le : 4+j.val ≤ number st) :
      (s.early j).a = (p.early j).a ∧ (s.early j).b = (p.early j).b :=
    Prod.mk.inj (reveal (congrFun early j) le)
  have es (j : Fin 9) (lt : 4+j.val < number st) : s.early j = p.early j :=
    msgs (ep j lt.le).1 (ep j lt.le).2 (past (.first j) lt)
  have allE (ge : 13 ≤ number st) : s.early = p.early :=
    funext fun j => es j (by omega)
  have lp' (j : Fin 5) (le : 15+j.val ≤ number st) :
      (s.late j).a = (p.late j).a ∧ (s.late j).b = (p.late j).b :=
    Prod.mk.inj (reveal (congrFun late j) le)
  have ls' (j : Fin 5) (lt : 15+j.val < number st) : s.late j = p.late j :=
    msgs (lp' j lt.le).1 (lp' j lt.le).2 (past (.last j) lt)
  cases u <;> simp only [Kind.tag, Option.some.injEq, reduceCtorEq] at tag
  all_goals subst st; simp only [Kind.hit,Kind.attach,headerOK,number] at *
  · exact ⟨pg,hit⟩
  · exact ⟨pg,form (by decide),hit⟩
  · exact ⟨reveal tail (by decide),hit⟩
  · obtain ⟨a,b,d,f⟩ := start (by decide)
    exact ⟨a,b,d,f,hit⟩
  · have ez : s.ζ = p.ζ := past .link (by decide)
    have eu := allE (by decide)
    exact ⟨(start (by decide)).2.2.2,eu,reveal h (by decide),ez,by rw [ls,lp,eu,ez],
      reveal g (by decide),hit⟩
  · exact ⟨(start (by decide)).2.2.2,allE (by decide),reveal h (by decide),hit⟩
  · rename_i _ _ j _
    exact ⟨init (by omega),⟨fun i hi => es i (by omega),ep j le_rfl⟩,hit⟩
  · rename_i _ _ j _
    exact ⟨init (by omega),allE (by omega),reveal h (by omega),
      ⟨fun i hi => ls' i (by omega),lp' j le_rfl⟩,hit⟩

end RationalSwitch.Wire.Deferred
