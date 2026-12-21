import ReverseBatch
import ReverseThree

/-! A deterministic reverse program, typed by its two predicates.
A cut checks only the coordinate identities of adjacent states. Its
constructor receives no recovery theorem for an intermediate state. -/
open Finset Polynomial
open scoped Classical
noncomputable section
namespace CST2.ReverseChain
open ReverseFold ReverseThree ReverseBatch DrawLaw BatchLaw
set_option maxHeartbeats 2600000
set_option maxRecDepth 4500

structure Leg {X Y : Type} (src : X → Prop) (dst : Y → Prop) where
  run : Y → Option X
  accept : Prop
  bad : Prop
  back : accept → ¬bad → ∀ y, dst y → ∃ x, run y = some x ∧ src x

variable {X Y Z : Type} {a : X → Prop} {b : Y → Prop} {c : Z → Prop}

def bind (p : Leg a b) (q : Leg b c) : Leg a c where
  run z := (q.run z).bind p.run
  accept := p.accept ∧ q.accept
  bad := p.bad ∨ q.bad
  back h ok z hz := by
    obtain ⟨y,hy,hb⟩ := q.back h.2 (fun u => ok (.inr u)) z hz
    obtain ⟨x,hx,ha⟩ := p.back h.1 (fun u => ok (.inl u)) y hb
    exact ⟨x,by rw [hy]; exact hx,ha⟩

def align (f : Y ≃ X) (h : ∀ y, b y ↔ a (f y)) : Leg a b where
  run y := some (f y)
  accept := True
  bad := False
  back _ _ y hy := ⟨_,rfl,(h y).mp hy⟩

def close (p : Leg a b) (x : Y) (finish fail : Prop)
    (h : finish → ¬fail → b x) : Leg a (fun _ : Unit => True) where
  run _ := p.run x
  accept := p.accept ∧ finish
  bad := p.bad ∨ fail
  back acc ok _ _ := p.back acc.1 (fun e => ok (.inl e)) x (h acc.2 fun e => ok (.inr e))

def correct {M F : Type} (W : M → Prop) (read : M → F) (answer : F)
    (out : Option M) : Prop :=
  ∃ m, out = some m ∧ W m ∧ (∀ z, W z → z = m) ∧ read m = answer

def execute {M : Type} (p : Leg a (fun _ : Unit => True)) (head : X → Option M) :=
  (p.run ()).bind head

theorem extract {M F : Type} (p : Leg a (fun _ : Unit => True))
    (head : X → Option M) (W : M → Prop) (read : M → F) (answer : F)
    (hh : ∀ x, a x → correct W read answer (head x))
    (acc : p.accept) (ok : ¬p.bad) : correct W read answer (execute p head) := by
  obtain ⟨x,hx,ha⟩ := p.back acc ok () trivial
  rw [execute,hx]
  exact hh x ha

theorem common {M F G : Type} {W : M → Prop} {read : M → F} {read' : M → G}
    {answer : F} {answer' : G} {out out' : Option M}
    (p : correct W read answer out) (q : correct W read' answer' out') :
    out = out' ∧ ∃ m, W m ∧ read m = answer ∧ read' m = answer' := by
  obtain ⟨x,hx,h,u,v⟩ := p
  obtain ⟨y,hy,h',_,v'⟩ := q
  obtain rfl := u y h'
  exact ⟨hx.trans hy.symm,_,h,v,v'⟩

section Turn
variable {E V W A U B C I : Type} [Field E] [Fintype E] [Fintype I]
  [AddCommGroup V] [Module E V] [Fintype V] [AddCommGroup W] [Module E W] [Fintype W]
  [AddCommGroup A] [Module E A] [Fintype A] [AddCommGroup U] [Module E U]
  [AddCommGroup B] [Module E B] [AddCommGroup C] [Module E C]
  {n N s T T₀ d R m : ℕ}
  (f : Step E (Fin n) V U) (g : Step E (Fin n) W B) (j : Step E (Fin n) A C)
  (l : Link f g) (k : Link g j)
  (hd : RankFilter.Dist f.D d) (hg : RankFilter.Dist g.D d)
  (hj : RankFilter.Dist j.D d) (hdt : d < T)
  (before : State E Y N) (π : (Fin 27 ⊕ Unit ⊕ I) ≃ Fin s)
  (shift : (Fin R → E) → Fin 27 → E) (flat : (V × V) ≃ Y)
  (e : (Fin m → E) ≃ₗ[E] ReplyModel.Pair E V)
  (κ : (Fin R → E) → E)
  (w : Tape (Fin R → E) (Batch E I N s) E)

/-- The batch identity is pointwise in every vector. It is a wiring
condition, independent of the agreement predicate and of acceptance. -/
def turn (T₀ : ℕ)
    (key : ∀ x, cubic f x = CubicLock.key e w.1 x)
    (batch : ∀ x, error before π shift (flat x) w.1 w.2.1 =
        old f x - (f.q.eval 0 + f.q.eval 1))
    (l : Link f g) (k : Link g j)
    (hd : RankFilter.Dist f.D d) (hg : RankFilter.Dist g.D d)
    (hj : RankFilter.Dist j.D d) (hdt : d < T) :
    Leg (valid before T₀) (input j T) :=
  let S := Restore.parents f.D f.f f.g f.mask T
  let data₀ := data before π shift (flat ∘ pick S (CubicLock.key e) κ)
  { run := fun y => (run f g j l k y).map flat
    accept := accepts f g j ∧ f.q.coeff 3 = κ w.1 ∧ ∀ i, w.2.1.1 i ∈ before.present
    bad := FiveKeys.lock e S w ∨ sample data₀ T₀ w ∨ cancel data₀ w ∨ charged f g j T
    back := by
      rintro ⟨ha,hc,hp⟩ ok y hy
      obtain ⟨x,hx,ss,he,hr,_⟩ := three f g j l k hd hg hj hdt
        (fun h => ok (.inr (.inr (.inr h)))) ha y hy
      refine ⟨flat x,by rw [hx]; rfl,?_⟩
      apply locked before π shift S (CubicLock.key e) κ flat T₀ w hp
        (fun h => ok (.inl h)) (fun h => ok (.inr (.inl h)))
        (fun h => ok (.inr (.inr (.inl h)))) x
      · apply Restore.mem_parents.mpr
        change T ≤ (rows f x).card
        rw [ss]
        exact hy.1
      · exact (key x).symm.trans (hr.symm.trans hc)
      · rw [batch,he,sub_self] }

end Turn
end CST2.ReverseChain
#print axioms CST2.ReverseChain.extract
#print axioms CST2.ReverseChain.common
