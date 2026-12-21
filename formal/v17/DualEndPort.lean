import DualEnd
import DualTurnBlock

/-! Construct the terminal verifier data from the final scalar port.
The eight frozen entries of either tail come from the two
four-component words at the start of its three-fold block. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.DualEndPort
open Tensor HonestBatch HonestRun HonestRows ReverseBatch DualEnd DualTurn
set_option maxHeartbeats 3500000
set_option maxRecDepth 9500

variable {E Y : Type} [Field E] {N i m : ℕ} {a : State E Y N}

section Layers
variable {n k : ℕ} (b : Block a n i k m)

/-- High-bit-first order in a two-component intermediate alphabet. -/
def bit {U : Type} (u : Bool) (x : U × U) : U :=
  if u then x.2 else x.1

def entries (l : Fin n) : Vec E 3 := fun z =>
  let u : Bool × Bool × Bool × Unit := z
  let x := bit u.1 (b.f.f l,b.f.g l)
  let y := bit u.2.1 (b.fg.pack.symm x)
  bit u.2.2.1 (b.gj.pack.symm y)

def pairs (l : Fin n) : Vec E 2 := fun z =>
  let u : Bool × Bool × Unit := z
  bit u.2.1 (b.gj.pack.symm (bit u.1 (b.g.f l,b.g.g l)))

def finalPair (l : Fin n) : Vec E 1 := fun z =>
  bit (show Bool × Unit from z).1 (b.j.f l,b.j.g l)

theorem first (l : Fin n) : fold b.f.t (entries b l) = pairs b l := by
  have he := congrArg b.fg.pack.symm (b.fg.leaf l)
  rw [map_add,map_smul,map_smul,LinearEquiv.symm_apply_apply] at he
  funext z
  change Bool × Bool × Unit at z
  obtain ⟨u,v,o⟩ := z
  change _ = bit v (b.gj.pack.symm (bit u (b.g.f l,b.g.g l)))
  rw [← he]
  cases u <;> cases v <;>
    simp [bit,Prod.smul_fst,Prod.smul_snd,map_add,map_smul] <;> rfl

theorem second (l : Fin n) : fold b.g.t (pairs b l) = finalPair b l := by
  have he := congrArg b.gj.pack.symm (b.gj.leaf l)
  rw [map_add,map_smul,map_smul,LinearEquiv.symm_apply_apply] at he
  funext z
  change Bool × Unit at z
  obtain ⟨v,o⟩ := z
  change _ = bit v (b.j.f l,b.j.g l)
  rw [← he]
  cases v <;> simp [bit,Prod.smul_fst,Prod.smul_snd] <;> rfl

def draws : Word E 3 := (b.f.t,b.g.t,b.j.t,())

theorem contraction (e : Fin 8 ≃ Word Bool 3) (l : Fin n) :
    dot (weights e (draws b)) (fun j => entries b l (e j)) =
      (1-b.j.t) • b.j.f l + b.j.t • b.j.g l := by
  refine (e.sum_comp (fun j => chi 3 (draws b) j * entries b l j)).trans ?_
  change value 3 (entries b l) (b.f.t,b.g.t,b.j.t,()) = _
  refine (value_fold (n:=2) (entries b l) b.f.t (b.g.t,b.j.t,())).symm.trans ?_
  rw [first]
  refine (value_fold (n:=1) (pairs b l) b.g.t (b.j.t,())).symm.trans ?_
  rw [second]
  refine (value_fold (n:=0) (finalPair b l) b.j.t ()).symm.trans ?_
  rw [value_last]
  rfl

end Layers

variable (b : Block a 8192 i 8 m)

def coeff (h : Vec E 8 →ₗ[E] E) : Vec E 8 := fun u => h (Pi.single u 1)

theorem expand (h : Vec E 8 →ₗ[E] E) (x : Vec E 8) :
    dot (coeff h) x = h x := by
  have hx : ∑ l, x l • (Pi.single l (1:E) : Vec E 8) = x := by
    funext l
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [← hx, map_sum]
  unfold dot coeff
  exact sum_congr rfl (fun _ _ => by rw [map_smul, smul_eq_mul, mul_comm])

def weight : Vec E 8 →ₗ[E] E :=
  (1-b.j.t) • b.j.a + b.j.t • b.j.b +
    (b.j.t*(1-b.j.t)) • (b.j.h + b.j.t • b.j.k)

structure Message (E : Type) [Field E] where
  x : Vec E 8
  d : Fin 32 → Fin 8192
  diff : Fin 8192 → Fin 7 → E
  η : Fin 32 → E
  t : Word E 8
  fs : List (Packet E)

/-- No separate identity for the residuals or the outgoing weight has to
be established when the block's leaves are used for authentication. -/
def build (e : Fin 8 ≃ Word Bool 3) (msg : Message E) : Terminal b.port where
  D l := coeff (b.j.D l)
  col l j := entries b l (e j)
  order := e
  point3 := draws b
  w := coeff (weight b)
  ν := b.j.q.eval b.j.t
  delta y := by rw [expand]; rfl
  residual y l := by rw [expand,contraction]; rfl
  x := msg.x
  d := msg.d
  diff := msg.diff
  η := msg.η
  t := msg.t
  fs := msg.fs

theorem evaluated (e : Fin 8 ≃ Word Bool 3) (msg : Message E)
    (l : Fin 8192) :
    leaf (build b e msg) l = Packing.decode (weights e (draws b))
      (b.j.D l msg.x,msg.diff l) := by
  unfold leaf
  change Packing.decode _ (dot (coeff (b.j.D l)) msg.x,msg.diff l) = _
  rw [expand]
  rfl

end CST2.DualEndPort
