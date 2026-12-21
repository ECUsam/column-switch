import Canonical

/-! Uniform independent draws on the five-coordinate tape. A history
fixes a prefix, so its completions are in bijection with the remaining
coordinates. Every unused coordinate cancels from the probability. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.DrawLaw
open ProductAverage Filtration

abbrev Tape (Z B E : Type) := Z × B × E × E × E

def hist (Z B E : Type) : ℕ → Setoid (Tape Z B E) :=
  Prefix.history (fun w => w.1) (fun w => w.2.1)
    (fun w => w.2.2.1) (fun w => w.2.2.2.1)

variable {Z B E : Type}

def drop (x : Tape Z B E) : Canonical.Law Z B E :=
  (x.1,x.2.1,x.2.2.1,x.2.2.2.1)

theorem suffix {Ω U : Type} [Fintype Ω] [Fintype U]
    (R : Setoid Ω) (A : Ω → Prop) (x : Ω) (take : Ω → U) (put : U → Ω)
    (hi : Function.LeftInverse take put)
    (hf : ∀ w, R.r x w ↔ put (take w) = w) :
    avg R (ind A) x = prob (fun u => A (put u)) := by
  have he : fiber R x = univ.image put := by
    ext w
    rw [mem_fiber,hf,mem_image]
    constructor
    · exact fun h => ⟨take w, mem_univ _,h⟩
    · rintro ⟨u,_,rfl⟩
      rw [hi u]
  rw [avg,he,sum_image hi.injective.injOn,card_image_of_injective _ hi.injective,
    card_univ,prob]
  simp [ind]

theorem marginal {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y] (F : X → Prop) :
    prob (fun w : X × Y => F w.1) = prob F := by
  have h : univ.filter (fun w : X × Y => F w.1) =
      (univ.filter F) ×ˢ (univ : Finset Y) := by
    ext w
    simp
  have hy : (Fintype.card Y : ℚ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  unfold prob
  rw [h,card_product,card_univ,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul]
  exact mul_div_mul_right _ _ hy

variable [Fintype Z] [Fintype B] [Fintype E]

theorem pull [Nonempty Z] [Nonempty B] [Nonempty E] (A : Canonical.Law Z B E → Prop) :
    prob (fun w : Tape Z B E => A (drop w)) = prob A := by
  let x : Tape Z B E := Classical.choice inferInstance
  let put : Canonical.Law Z B E × E → Tape Z B E :=
    fun t => (t.1.1,t.1.2.1,t.1.2.2.1,t.1.2.2.2,t.2)
  refine (Adaptive.avg_prob (fun w => A (drop w)) x).symm.trans ?_
  exact (suffix ⊤ _ x (fun w => (drop w,w.2.2.2.2)) put
    (fun _ => rfl) (fun _ => ⟨fun _ => rfl,fun _ => trivial⟩)).trans
      (marginal (Y := E) A)

theorem avg0 [Nonempty B] [Nonempty E] (F : Z → Prop) (x : Tape Z B E) :
    avg (hist Z B E 0) (ind (fun w => F w.1)) x = prob F := by
  rw [show hist Z B E 0 = ⊤ from rfl, Adaptive.avg_prob]
  exact marginal (Y := B × E × E × E) F

theorem avg1 [Nonempty E] (F : Z → B → Prop) (x : Tape Z B E) :
    avg (hist Z B E 1) (ind (fun w => F w.1 w.2.1)) x = prob (F x.1) := by
  refine (suffix _ _ x Prod.snd (fun t => (x.1,t)) (fun _ => rfl) ?_).trans
    (marginal (Y := E × E × E) (F x.1))
  intro w
  change x.1 = w.1 ↔ (x.1,w.2) = w
  cases w
  simp

theorem avg2 [Nonempty E] (F : Z → B → E → Prop) (x : Tape Z B E) :
    avg (hist Z B E 2) (ind (fun w => F w.1 w.2.1 w.2.2.1)) x = prob (F x.1 x.2.1) := by
  refine (suffix _ _ x (fun w => w.2.2) (fun t => (x.1,x.2.1,t)) (fun _ => rfl) ?_).trans
    (marginal (Y := E × E) (F x.1 x.2.1))
  rintro ⟨z,b,t⟩
  change (x.1,x.2.1) = (z,b) ↔ (x.1,x.2.1,t) = (z,b,t)
  simp

theorem avg3 [Nonempty E] (F : Z → B → E → E → Prop) (x : Tape Z B E) :
    avg (hist Z B E 3) (ind (fun w => F w.1 w.2.1 w.2.2.1 w.2.2.2.1)) x =
      prob (F x.1 x.2.1 x.2.2.1) := by
  refine (suffix _ _ x (fun w => w.2.2.2) (fun t => (x.1,x.2.1,x.2.2.1,t))
    (fun _ => rfl) ?_).trans (marginal (Y := E) (F x.1 x.2.1 x.2.2.1))
  rintro ⟨z,b,r,t⟩
  change ((x.1,x.2.1),x.2.2.1) = ((z,b),r) ↔ (x.1,x.2.1,x.2.2.1,t) = (z,b,r,t)
  simp [and_assoc]

theorem avg4 (F : Z → B → E → E → E → Prop) (x : Tape Z B E) :
    avg (hist Z B E 4) (ind (fun w => F w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2)) x =
      prob (F x.1 x.2.1 x.2.2.1 x.2.2.2.1) := by
  refine suffix _ _ x (fun w => w.2.2.2.2) (fun t => (x.1,x.2.1,x.2.2.1,x.2.2.2.1,t))
    (fun _ => rfl) ?_
  rintro ⟨z,b,r,s,t⟩
  change (((x.1,x.2.1),x.2.2.1),x.2.2.2.1) = (((z,b),r),s) ↔
    (x.1,x.2.1,x.2.2.1,x.2.2.2.1,t) = (z,b,r,s,t)
  simp [and_assoc]

end CST2.DrawLaw
#print axioms CST2.DrawLaw.suffix
#print axioms CST2.DrawLaw.marginal
#print axioms CST2.DrawLaw.pull
#print axioms CST2.DrawLaw.avg0
#print axioms CST2.DrawLaw.avg1
#print axioms CST2.DrawLaw.avg2
#print axioms CST2.DrawLaw.avg3
#print axioms CST2.DrawLaw.avg4
