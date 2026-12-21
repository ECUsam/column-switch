import V16SwitchFirst
import V16SwitchLink

/-! Both child tables are determined at every permissible prefix.
Before the second_weight challenge the mask is frozen. The leaf values are
contractions of the parent leaves at the preceding challenges. -/
open Finset Polynomial
open scoped Classical
noncomputable section
namespace CST2.V16Switch
open DualTurn ReplyModel HonestRun ReverseFold FoldStage FoldMaps
open WorkNumbers (Stage)
set_option maxHeartbeats 950000
set_option maxRecDepth 12000

variable {E Y : Type} [Field E] {N n i k m Z : ℕ}
    {a : ReverseBatch.State E Y N} (b : Block a n i k m) {d : Stage}

def childRows (t : E) := combine b.fg b.f.f b.f.g t
def grandRows (t u : E) :=
  combine b.gj (fun j => (childRows b t j).1) (fun j => (childRows b t j).2) u

theorem child_at : childRows b b.f.t = fun j => (b.g.f j,b.g.g j) := combine_at b.fg

theorem grand_at : grandRows b b.f.t b.g.t = fun j => (b.j.f j,b.j.g j) := by
  rw [grandRows,child_at]
  exact combine_at b.gj

def p₂ (t : E) := push b.fg.join t
def p₃ (t u : E) := (push b.gj.join u).comp (p₂ b t)

def z₂ (t : E) (z : Fin 34 → E) :=
  dual b.fg.join (lock t _ (b.directions (Eliminate.H m z)))

def z₃ (t u : E) (z : Fin 34 → E) :=
  dual b.gj.join (mix u _ (z₂ b t z))

def actual := start b (b.draw,b.scalar,b.extra) + changeBy b (b.draw,b.scalar,b.extra) b.seed

theorem current : (actual b).1 = (b.f.a,b.f.b) := by
  rw [actual,expansion,b.weightA,b.weightB]

theorem second_weight : (b.g.a,b.g.b) = (p₂ b b.f.t (actual b)).1 + z₂ b b.f.t b.seed := by
  rw [transmit b.fg,map_add,b.direction,← current b]
  rfl

theorem following (ok : b.checked) :
    (b.j.a,b.j.b) = (p₃ b b.f.t b.g.t (actual b)).1 + z₃ b b.f.t b.g.t b.seed := by
  obtain ⟨_,_,_,_,_,_,gh,gk,_⟩ := ok
  rw [transmit b.gj,gh,gk,show ((0,0) : Pair E (Vec E (k+1))) = 0 from rfl,
    map_zero,add_zero,second_weight b,map_add,map_add]
  rfl

variable [Fintype E] (hd : b.setup Z) (hl : Listed b d)

def table₂ : Table E (Vec E (k+1)) (E × E) (BatchDraw E N i × E) n Z d.T d.L 34 where
  D := b.g.D
  F₀ x j := (childRows b x.2 j).1
  F₁ x j := (childRows b x.2 j).2
  present _ := b.g.mask
  a₀ x := p₂ b x.2 (start b x.1)
  A x := (p₂ b x.2).comp (changeBy b x.1)
  dist := inherit_dist b.gj hd
  lists _ := descend b.fg hl

def table₃ : Table E (Vec E k) E (BatchDraw E N i × E × E) n Z d.T d.L 34 where
  D := b.j.D
  F₀ x j := (grandRows b x.2.1 x.2.2 j).1
  F₁ x j := (grandRows b x.2.1 x.2.2 j).2
  present _ := b.j.mask
  a₀ x := p₃ b x.2.1 x.2.2 (start b x.1)
  A x := (p₃ b x.2.1 x.2.2).comp (changeBy b x.1)
  dist := hd
  lists _ := descend b.gj (descend b.fg hl)

theorem at₂ (ok : b.checked) {q : BatchDraw E N i × E → (Fin 34 → E) → E[X]}
    (hq : b.g.q = q (b.tape.2.1,b.f.t) b.seed) :
    b.g = atDraw (table₂ b hd hl) false
      (fun x => second x.2 b.directions (dual b.fg.join))
      q (b.tape.2.1,b.f.t) b.seed b.g.t := by
  obtain ⟨_,_,_,_,_,_,gh,gk,_⟩ := ok
  obtain ⟨ha,hb⟩ := split_step (x:=p₂ b b.f.t (actual b)) (second_weight b)
  simp only [atDraw,table₂,child_at,LinearMap.comp_apply,← map_add,← hq]
  exact congrArg₂ (fun h k' =>
    (⟨b.g.D,b.g.mask,b.g.f,b.g.g,b.g.a,b.g.b,h,k',b.g.q,b.g.t⟩ :
      Step E (Fin n) (Vec E (k+1)) (E × E))) gh gk |>.trans (by rw [ha,hb]; rfl)

theorem at₃ (ok : b.checked) {q : BatchDraw E N i × E × E → (Fin 34 → E) → E[X]}
    (hq : b.j.q = q (b.tape.2.1,b.f.t,b.g.t) b.seed) :
    b.j = atDraw (table₃ b hd hl) false
      (fun x => third x.2.1 x.2.2 b.directions (dual b.fg.join) (dual b.gj.join))
      q (b.tape.2.1,b.f.t,b.g.t) b.seed b.j.t := by
  obtain ⟨ha,hb⟩ := split_step (x:=p₃ b b.f.t b.g.t (actual b)) (following b ok)
  obtain ⟨_,_,_,_,_,_,_,_,jh,jk⟩ := ok
  simp only [atDraw,table₃,grand_at,LinearMap.comp_apply,← map_add,← hq]
  exact congrArg₂ (fun h k' =>
    (⟨b.j.D,b.j.mask,b.j.f,b.j.g,b.j.a,b.j.b,h,k',b.j.q,b.j.t⟩ :
      Step E (Fin n) (Vec E k) E)) jh jk |>.trans (by rw [ha,hb]; rfl)

end CST2.V16Switch
#print axioms CST2.V16Switch.second_weight
#print axioms CST2.V16Switch.following
#print axioms CST2.V16Switch.at₂
#print axioms CST2.V16Switch.at₃
