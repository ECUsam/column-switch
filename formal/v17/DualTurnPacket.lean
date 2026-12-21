import DualTurn

/-! Arithmetic parser for the scalar replies. The tag-24 cubic is fixed
before the sample. Tag 25 supplies the other three transmitted coefficients.
Each tag 11 supplies two coefficients. The missing linear coefficient is
determined by the current scalar claim. -/
open Finset Polynomial
noncomputable section
namespace CST2.DualTurn
open ReverseBatch
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000

variable {E : Type} [Field E]

structure Packet (E : Type) where
  first : Fin 3 → E
  second : Fin 2 → E
  third : Fin 2 → E

def decoded (v a c h d : E) : E[X] :=
  C a + C (v-a-a-c-h-d) * X^1 + C c * X^2 + C h * X^3 + C d * X^4

def update (v a c h d t : E) : E :=
  a + t * ((v-a-a-c-h-d) + t * (c + t * (h + t * d)))

theorem decoded_eval (v a c h d t : E) :
    (decoded v a c h d).eval t = update v a c h d t := by
  simp only [decoded,eval_add,eval_mul,eval_pow,eval_X,eval_C,update]
  ring

theorem decoded_sum (v a c h d : E) :
    (decoded v a c h d).eval 0 + (decoded v a c h d).eval 1 = v := by
  rw [decoded_eval,decoded_eval]
  unfold update
  ring

theorem decoded_lock (v a c h d : E) : (decoded v a c h d).coeff 3 = h := by
  simp only [decoded,coeff_add,coeff_C_mul_X_pow,coeff_C]
  simp

theorem base_degree (a b c : E) :
    (C a + C b * X^1 + C c * X^2).natDegree ≤ 2 := by
  apply (natDegree_add_le ..).trans
  refine max_le ?_ (natDegree_C_mul_X_pow_le ..)
  apply (natDegree_add_le ..).trans
  exact max_le (by simp) ((natDegree_C_mul_X_pow_le ..).trans (by decide))

theorem decoded_degree (v a c h d : E) : (decoded v a c h d).natDegree ≤ 4 := by
  unfold decoded
  apply (natDegree_add_le ..).trans
  refine max_le ?_ (natDegree_C_mul_X_pow_le ..)
  apply (natDegree_add_le ..).trans
  exact max_le ((base_degree ..).trans (by decide))
    ((natDegree_C_mul_X_pow_le ..).trans (by decide))

theorem decoded_plain (v a c : E) : (decoded v a c 0 0).natDegree ≤ 2 := by
  simp only [decoded,map_zero,zero_mul,add_zero]
  exact base_degree ..

variable {Y : Type} {N n i k m : ℕ}

def Block.packets {a : State E Y N} (b : Block a n i k m)
    (x : Fin (28+i) → E) (p : Packet E) : Prop :=
  let v := b.ν + ∑ t, BatchWire.weight (slots i) (shifts b.seed) (b.scalar,b.extra) t * x t
  let u := update v (p.first 0) (p.first 1) b.announced (p.first 2) b.f.t
  let r := update u (p.second 0) (p.second 1) 0 0 b.g.t
  b.f.q = decoded v (p.first 0) (p.first 1) b.announced (p.first 2) ∧
  b.g.q = decoded u (p.second 0) (p.second 1) 0 0 ∧
  b.j.q = decoded r (p.third 0) (p.third 1) 0 0 ∧
  b.g.h = 0 ∧ b.g.k = 0 ∧ b.j.h = 0 ∧ b.j.k = 0

theorem Block.packets_wire {a : State E Y N} (b : Block a n i k m)
    {x : Fin (28+i) → E} {p : Packet E} (ha : b.packets x p) : b.onWire x := by
  unfold Block.packets at ha
  dsimp only at ha
  obtain ⟨hf,hg,hj,hz⟩ := ha
  unfold Block.onWire ReverseThree.accepts
  rw [hf,hg,hj,decoded_sum,decoded_sum,decoded_sum,decoded_eval,decoded_eval]
  exact ⟨rfl,⟨rfl,rfl⟩,decoded_lock ..,decoded_degree ..,decoded_plain ..,decoded_plain ..,hz⟩

variable {a : State E Y 65536} (s : Switches a)

def Switches.packets (x : Fin 108 → E) (y : Fin 41 → E) (f g : Packet E) : Prop :=
  s.first.packets x f ∧ s.second.packets y g

theorem Switches.packets_wire {x : Fin 108 → E} {y : Fin 41 → E}
    {f g : Packet E} (ha : s.packets x y f g) : s.onWire x y :=
  ⟨s.first.packets_wire ha.1,s.second.packets_wire ha.2⟩

end CST2.DualTurn
