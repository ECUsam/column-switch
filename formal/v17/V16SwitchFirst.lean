import V16SwitchSheet

/-! Canonical first table. A repeated row contributes once for each
draw position. Its two weight increments and the increment of the
scalar claim share the same affine coefficient in the 34 seeds. -/
open Finset Polynomial
open scoped Classical
noncomputable section
namespace CST2.V16Switch
open BatchWire DualTurn AffineBatch ReplyModel HonestRun ReverseFold FoldStage
open WorkNumbers (Stage)
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

variable {E Y : Type} [Field E] {N n i k m Z : ℕ}
    {a : ReverseBatch.State E Y N} (b : Block a n i k m) {d : Stage}

def offset (x : BatchDraw E N i) := weight (slots i) (fun _ => 0) x.2

def variation (E : Type) [Field E] (i : ℕ) (t : Fin (28+i)) :
    (Fin 34 → E) →ₗ[E] E :=
  match (slots i).symm t with
  | .inl j => LinearMap.proj (R:=E) (φ:=fun _ : Fin 34 => E) ⟨j.val,by omega⟩
  | .inr _ => 0

theorem coefficient (x : BatchDraw E N i) (z : Fin 34 → E) (t : Fin (28+i)) :
    offset x t + variation E i t z = weight (slots i) (shifts z) x.2 t := by
  unfold offset weight variation
  cases (slots i).symm t with
  | inl j => simp [shifts,add_comm]
  | inr j => cases j <;> simp

def initialPack : Pack E (Vec E (k+2)) := ((b.left,b.right),b.ν)

def increment (x : BatchDraw E N i) (t : Fin (28+i)) : Pack E (Vec E (k+2)) :=
  ((b.A (x.1 t),b.B (x.1 t)),b.leaf (x.1 t))

def start (x : BatchDraw E N i) := base (initialPack b) (increment b x) (offset x)
def changeBy (x : BatchDraw E N i) := linear (increment b x) (variation E i)

theorem expansion (x : BatchDraw E N i) (z : Fin 34 → E) :
    start b x + changeBy b x z =
      let η := weight (slots i) (shifts z) x.2
      ((bump b.left b.A x.1 η,bump b.right b.B x.1 η),nextClaim b.ν b.leaf x.1 η) := by
  unfold start changeBy
  rw [← AffineBatch.update_eq]
  apply Prod.ext
  · apply Prod.ext <;>
      simp [AffineBatch.update,coefficient,initialPack,increment,bump,Prod.fst_sum,Prod.snd_sum]
  · simp [AffineBatch.update,coefficient,initialPack,increment,nextClaim,Prod.snd_sum]

variable [Fintype E]

def Listed (d : Stage) : Prop :=
  ActualPoints.ListBound (fun i => (b.f.D i).prodMap (b.f.D i)) b.f.mask d.T d.L

variable (hd : b.setup Z) (hl : Listed b d)

def table₁ : Table E (Vec E (k+2)) ((E × E) × (E × E)) (BatchDraw E N i) n Z d.T d.L 34 where
  D := b.f.D
  F₀ := fun _ => b.f.f
  F₁ := fun _ => b.f.g
  present := fun _ => b.f.mask
  a₀ := start b
  A := changeBy b
  dist := inherit_dist b.fg (inherit_dist b.gj hd)
  lists _ := hl

theorem claim₁ :
    ((table₁ b hd hl).a₀ b.tape.2.1 + (table₁ b hd hl).A b.tape.2.1 b.seed).2 =
      nextClaim b.ν b.leaf b.draw (weight (slots i) (shifts b.seed) (b.scalar,b.extra)) :=
  congrArg Prod.snd (expansion b b.tape.2.1 b.seed)

theorem at₁ {q : BatchDraw E N i → (Fin 34 → E) → E[X]}
    (hq : b.f.q = q b.tape.2.1 b.seed) :
    b.f = atDraw (table₁ b hd hl) true (fun _ => b.directions.toLinearMap)
      q b.tape.2.1 b.seed b.f.t := by
  have h : start b b.tape.2.1 + changeBy b b.tape.2.1 b.seed =
      ((b.f.a,b.f.b),nextClaim b.ν b.leaf b.draw
        (weight (slots i) (shifts b.seed) (b.scalar,b.extra))) := by
    rw [b.weightA,b.weightB]
    exact expansion b b.tape.2.1 b.seed
  have u : b.f.h = (b.directions (Eliminate.H m b.seed)).1 := congrArg Prod.fst b.direction
  have v : b.f.k = (b.directions (Eliminate.H m b.seed)).2 := congrArg Prod.snd b.direction
  simp only [atDraw,table₁,h,left,right,c₀,c₁,ite_true,LinearEquiv.coe_coe,← u,← v,← hq]

end CST2.V16Switch
#print axioms CST2.V16Switch.coefficient
#print axioms CST2.V16Switch.expansion
#print axioms CST2.V16Switch.claim₁
#print axioms CST2.V16Switch.at₁
