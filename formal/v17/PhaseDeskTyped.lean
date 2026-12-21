import PhaseHook

/-! A typed key instruction chooses one finite decoder and one of the
protocol's primitive tests. A raw renaming also changes the coordinate
map in a switch cylinder. A limb instruction permits every successful
prefix of its fixed word tape. -/
open scoped Classical
noncomputable section
namespace CST2.PhaseDeskTyped
open PhaseRule WorkNumbers DrawLaw TapeFees
set_option maxHeartbeats 4200000
set_option maxRecDepth 8200

variable {T U Z B E : Type} {r : Profile} {q : ℚ}

theorem rename_read {i : ℕ} {read : Tape Z B E → U}
    (pos : Read Z B E U i read) (e : T ≃ U) :
    Read Z B E T i (fun w => e.symm (read w)) := by
  cases pos with
  | seed a => exact .seed (a.trans e.symm)
  | old a => exact .old (a.trans e.symm)
  | first a => exact .first (a.trans e.symm)
  | second a => exact .second (a.trans e.symm)
  | last a => exact .last (a.trans e.symm)

theorem rename_cylinder [Fintype Z] [Fintype B] [Fintype E]
    (p : ℕ → Tape Z B E → Prop) (l b c : Tape Z B E → Prop) (f : ℕ → Tape Z B E → Prop)
    (i : Fin 5) (read : Tape Z B E → U) (w : Tape Z B E) (e : T ≃ U) :
    cylinder p l b c f i read w ∘ e =
      cylinder p l b c f i (fun v => e.symm (read v)) w := by
  funext y
  simp only [Function.comp_apply,cylinder,Equiv.symm_apply_eq]

theorem rename {f : U → Prop} (e : T ≃ U) (h : Primitive U r f q) :
    Primitive T r (f ∘ e) q := by
  cases h with
  | dormant h => exact .dormant h
  | anchor o a ht hl => exact .anchor o (e.trans a) ht hl
  | projection o a ht hl hz hq => exact .projection o (e.trans a) ht hl hz hq
  | last a v d hn hs ht => exact .last a v (e.trans d) hn hs ht
  | batch a v d b hq => exact .batch a v d (e.trans b) hq
  | quadratic v w g d hq hg => exact .quadratic v w g (e.trans d) hq hg
  | turn a S d w ht hQ hm hR hn hT hs hL u pos r₁ r₂ r₃ =>
    rw [rename_cylinder]
    exact .turn a S d w ht hQ hm hR hn hT hs hL u (rename_read pos e) r₁ r₂ r₃

inductive Decoder (T U : Type) [Fintype U] : Type 1
  | raw (e : T ≃ U)
  | words {W : Type} [Fintype W] [Nonempty W] {n : ℕ}
      (e : T ≃ (Fin n → W)) (p : LimbProduct.Schedule W U) (base : U)

inductive Op (T : Type) (r : Profile) (q : ℚ) : Type 1
  | idle (h : 0 ≤ q)
  | test {U : Type} [Fintype U] (d : Decoder T U) (f : U → Prop)
      (cert : Primitive U r f q)

variable [Fintype U]

def event (d : Decoder T U) (f : U → Prop) : T → Prop :=
  match d with
  | .raw e => f ∘ e
  | @Decoder.words _ _ _ _W _ _ _n e p _ => prefixTest p f ∘ e

def predicate : Op T r q → T → Prop
  | .idle _ => fun _ => False
  | @Op.test _ _ _ _U _ d f _ => event d f

theorem law (o : Op T r q) : Rule T r (predicate o) q := by
  cases o with
  | idle h => exact .raw (.dormant h)
  | test d f h =>
    cases d with
    | raw e => exact .raw (rename e h)
    | words e p b => exact .words e p b h

def accepted (d : Decoder T U) (y : T) (x : U) : Prop :=
  match d with
  | .raw e => e y = x
  | @Decoder.words _ _ _ _W _ _ n e p _ => ∃ j, ∃ hj : j ≤ n,
      LimbSampling.run j (LimbProduct.program p) (LimbCutoff.take hj (e y)) = some x

theorem unique (d : Decoder T U) {y : T} {x z : U}
    (hx : accepted d y x) (hz : accepted d y z) : x = z := by
  cases d with
  | raw e => exact Eq.trans (Eq.symm hx) hz
  | words e p b =>
    obtain ⟨j,hj,ex⟩ := hx
    obtain ⟨k,hk,ez⟩ := hz
    exact Option.some.inj ((LimbCutoff.extend hj _ _ _ ex).symm.trans
      (LimbCutoff.extend hk _ _ _ ez))

theorem meaning (d : Decoder T U) (f : U → Prop) (y : T) :
    event d f y ↔ ∃ x, accepted d y x ∧ f x := by
  cases d with
  | raw e => simp [event,accepted]
  | words e p b =>
    constructor
    · rintro ⟨j,hj,x,hit,h⟩
      exact ⟨x,⟨j,hj,hit⟩,h⟩
    · rintro ⟨x,⟨j,hj,hit⟩,h⟩
      exact ⟨j,hj,x,hit,h⟩

end CST2.PhaseDeskTyped
#print axioms CST2.PhaseDeskTyped.rename_read
#print axioms CST2.PhaseDeskTyped.rename_cylinder
#print axioms CST2.PhaseDeskTyped.rename
#print axioms CST2.PhaseDeskTyped.law
#print axioms CST2.PhaseDeskTyped.unique
#print axioms CST2.PhaseDeskTyped.meaning
