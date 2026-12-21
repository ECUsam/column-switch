import V16SwitchRate
import AppendixA
import DualTurn
import LiveCharge

/-! A Hybrid turn expressed as three synchronized tables. The data
are linear maps, prefix-indexed replies and code/list properties. The
verifier checks supply legality. Each set of parents comes from the
frozen first table, not the list after sampling the old word. -/
open Finset Polynomial
open scoped Classical
noncomputable section
namespace CST2.V16Switch
open DrawLaw BatchLaw FoldStage ReplyModel DualTurn HonestRun ReverseFold
open WorkNumbers (Stage)
set_option maxHeartbeats 550000
set_option maxRecDepth 12000

variable {E Y : Type} [Field E] [Fintype E] {N n i k m Z : ℕ}
    {a : ReverseBatch.State E Y N} {b : Block a n i k m} {o d : Stage}

abbrev BatchDraw (E : Type) (N i : ℕ) := Batch E (Fin i) N (28+i)
abbrev TurnTape (E : Type) (N i : ℕ) := Tape (Fin 34 → E) (BatchDraw E N i) E

/- Use the same enumeration as FiveKeys, which is polymorphic in I.
This avoids unfolding products of all the values of a 34-word tape. -/
@[instance_reducible]
def enumeration (E I : Type) [Fintype E] [Fintype I] (N i : ℕ) :
    Fintype (Batch E I N (28+i)) := inferInstance

@[instance_reducible]
def batchFinite (E : Type) [Fintype E] (N i : ℕ) : Fintype (BatchDraw E N i) :=
  enumeration E (Fin i) N i

attribute [local instance 2100] batchFinite

structure Sheet (b : Block a n i k m) (o d : Stage) (Z : ℕ) where
  row : Row o d Z
  message : m = o.k
  oldRows : N = o.n
  samples : 28+i = o.s
  rows : n = d.n
  first : Table E (Vec E (k+2)) ((E × E) × (E × E)) (BatchDraw E N i) n Z d.T d.L 34
  second : Table E (Vec E (k+1)) (E × E) (BatchDraw E N i × E) n Z d.T d.L 34
  third : Table E (Vec E k) E (BatchDraw E N i × E × E) n Z d.T d.L 34
  e₂ : (Vec E (k+2) →ₗ[E] E) ≃ₗ[E] Pair E (Vec E (k+1))
  e₃ : (Vec E (k+1) →ₗ[E] E) ≃ₗ[E] Pair E (Vec E k)
  q₁ : BatchDraw E N i → (Fin 34 → E) → E[X]
  q₂ : BatchDraw E N i × E → (Fin 34 → E) → E[X]
  q₃ : BatchDraw E N i × E × E → (Fin 34 → E) → E[X]
  draw₁ : b.f = atDraw first true (fun _ => b.directions.toLinearMap) q₁
    b.tape.2.1 b.seed b.f.t
  draw₂ : b.g = atDraw second false (fun x => FoldMaps.second x.2 b.directions e₂) q₂
    (b.tape.2.1,b.f.t) b.seed b.g.t
  draw₃ : b.j = atDraw third false (fun x => FoldMaps.third x.2.1 x.2.2 b.directions e₂ e₃)
    q₃ (b.tape.2.1,b.f.t,b.g.t) b.seed b.j.t
  claim : (first.a₀ b.tape.2.1 + first.A b.tape.2.1 b.seed).2 =
    BatchWire.nextClaim b.ν b.leaf b.draw
      (BatchWire.weight (slots i) (shifts b.seed) (b.scalar,b.extra))

variable (s : Sheet b o d Z)

def rates (E : Type) [Fintype E] (d : Stage) :=
  FoldRule.charge true (Fintype.card E) d.k 34 d.L

def r₁ := FoldRule.rule true d.k 1 s.first (fun _ => b.directions.toLinearMap) s.q₁
def r₂ := FoldRule.rule true d.k 2 s.second (fun x => FoldMaps.second x.2 b.directions s.e₂) s.q₂
def r₃ := FoldRule.rule true d.k 3 s.third
  (fun x => FoldMaps.third x.2.1 x.2.2 b.directions s.e₂ s.e₃) s.q₃

def early := FoldDraws.events (rates E d) (r₁ s) (r₂ s) (r₃ s)
def folds := FoldDraws.fold (rates E d) (r₁ s) (r₂ s) (r₃ s)

include s in
theorem parents : (b.parents d.T).card ≤ d.L := by
  have hd : b.f.D = s.first.D := congrArg Step.D s.draw₁
  have hm : b.f.mask = s.first.present b.tape.2.1 := congrArg Step.mask s.draw₁
  unfold Block.parents
  rw [hd,hm]
  exact Restore.parents_card _ _ (s.first.lists _)

theorem shape (r : Row o d Z) : o.n ≠ 0 ∧ Z < d.T ∧ d.T ≤ d.n := by
  cases r <;> decide

include s in
theorem nonzero : NeZero N := ⟨fun hz => (shape s.row).1 (s.oldRows.symm.trans hz)⟩

theorem prefixes {p : ℕ} (hp : p = 2013265921 ∨ p = 2130706433)
    (hq : Fintype.card E = p^6) :
    Adaptive.PrefixBounds (hist _ _ _) (early s)
      (SharpEntry.budget true true (Fintype.card E) n Z d.T d.L m 34 d.k) := by
  let _ := nonzero s
  have ht := (shape s.row).2
  have hc : PrefixBudget.initialCost
      (SharpEntry.budget true true (Fintype.card E) n Z d.T d.L m 34 d.k) < 1 := by
    rw [hq,s.rows,s.message]
    exact init s.row hp
  exact (AppendixA.closed true true d.k s.first s.second s.third b.directions s.e₂ s.e₃
    s.q₁ s.q₂ s.q₃ (b.parents d.T) (b.dataAt d.T) o.T ht.1 (ht.2.trans_eq s.rows.symm)
    (.inr rfl) (parents s) hc).2.1

theorem sync (ok : b.checked) :
    folds s 1 b.tape = fault b.f d.T ∧
    folds s 2 b.tape = ((b.f.t ≠ 0 ∧ b.f.t ≠ 1) ∧ fault b.g d.T) ∧
    folds s 3 b.tape =
      (((b.f.t ≠ 0 ∧ b.f.t ≠ 1) ∧ (b.g.t ≠ 0 ∧ b.g.t ≠ 1)) ∧ fault b.j d.T) := by
  obtain ⟨he,_,_,hf,hg,hj,_⟩ := ok
  have l₁ : legal true (s.first.a₀ b.tape.2.1 + s.first.A b.tape.2.1 b.seed)
      (s.q₁ b.tape.2.1 b.seed) := by
    have eq : b.f.q = s.q₁ b.tape.2.1 b.seed := congrArg Step.q s.draw₁
    rw [← eq]
    exact ⟨hf,he.trans s.claim.symm⟩
  have l₂ : (s.q₂ (b.tape.2.1,b.f.t) b.seed).natDegree ≤ 2 := by
    have eq : b.g.q = s.q₂ (b.tape.2.1,b.f.t) b.seed := congrArg Step.q s.draw₂
    exact eq ▸ hg
  have l₃ : (s.q₃ (b.tape.2.1,b.f.t,b.g.t) b.seed).natDegree ≤ 2 := by
    have eq : b.j.q = s.q₃ (b.tape.2.1,b.f.t,b.g.t) b.seed := congrArg Step.q s.draw₃
    exact eq ▸ hj
  have x := test_iff s.first (fun _ => b.directions.toLinearMap) s.q₁
    b.tape.2.1 b.seed b.f.t true d.k 1 l₁
  have y := test_iff s.second (fun u => FoldMaps.second u.2 b.directions s.e₂) s.q₂
    (b.tape.2.1,b.f.t) b.seed b.g.t true d.k 2 l₂
  have z := test_iff s.third (fun u => FoldMaps.third u.2.1 u.2.2 b.directions s.e₂ s.e₃)
    s.q₃ (b.tape.2.1,b.f.t,b.g.t) b.seed b.j.t true d.k 3 l₃
  exact ⟨(propext x).trans (congrArg (fun f => fault f d.T) s.draw₁.symm),
    congrArg (fun P => (b.f.t ≠ 0 ∧ b.f.t ≠ 1) ∧ P)
      ((propext y).trans (congrArg (fun g => fault g d.T) s.draw₂.symm)),
    congrArg (fun P => ((b.f.t ≠ 0 ∧ b.f.t ≠ 1) ∧ (b.g.t ≠ 0 ∧ b.g.t ≠ 1)) ∧ P)
      ((propext z).trans (congrArg (fun j => fault j d.T) s.draw₃.symm))⟩

end CST2.V16Switch
#print axioms CST2.V16Switch.parents
#print axioms CST2.V16Switch.prefixes
#print axioms CST2.V16Switch.sync
