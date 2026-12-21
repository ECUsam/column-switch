import HeadRead
import TreeFreeze
import RootBinding

/-! Read exactly the archived symbols used in the head opening.
The wrapper's unique child has label false. Beneath that child are
the 16 bits of the physical address, most significant bit first.
The log stores addresses in reverse order internally. -/
open scoped Classical
noncomputable section
namespace CST2.HeadAuth
open Tensor ConcreteTrace TreeFreeze
set_option maxHeartbeats 2900000
set_option maxRecDepth 9500

def bits : {n : ℕ} → Word Bool n → List Bool
  | 0 => fun _ => []
  | n+1 => fun (x : Bool × Word Bool n) => x.1 :: bits x.2

theorem length_bits {n : ℕ} (x : Word Bool n) : (bits x).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨u,v⟩ := x
    exact congrArg Nat.succ (ih v)

theorem inject_bits (n : ℕ) : Function.Injective (bits (n:=n)) := by
  induction n with
  | zero => rintro ⟨⟩ ⟨⟩ _; rfl
  | succ n ih =>
    rintro ⟨a,u⟩ ⟨b,v⟩ h
    change a :: bits u = b :: bits v at h
    exact Prod.ext (List.cons.inj h).1 (ih (List.cons.inj h).2)

def coordinate : Fin 65536 ≃ Word Bool 16 :=
  (Equiv.ofBijective _ (TensorOrder.permutation (ExposureMatrix.clear 16))).symm

def route (j : Fin 65536) : List Bool := false :: bits (coordinate j)

theorem depth (j : Fin 65536) : (route j).length = 17 :=
  congrArg Nat.succ (length_bits (coordinate j))

theorem injective : Function.Injective route :=
  fun _ _ h => coordinate.injective (inject_bits 16 (List.cons.inj h).2)

variable {F L C : Type} [Field F] [Field L] [Algebra F L] [Fintype L] [Fintype C]
  {a b T : ℕ} {G : Fin 65536 → Fin 16384 → F}

structure Archive (S B : Type) (r : HeadRead.Input F L C a b G T) where
  tree : S
  root : digest
  body : Fin r.visible → B

variable {S B : Type} {r : HeadRead.Input F L C a b G T} (pack : Archive S B r)

def ask (s : S) (d : digest) (p : List Bool) (u : B) (v : Word Bool a → F) : Prop :=
  ∃ i, pack.tree = s ∧ pack.root = d ∧ route (r.addr i) = p ∧ pack.body i = u ∧ r.Y i = v

theorem requested (i : Fin r.visible) :
    ask pack pack.tree pack.root (route (r.addr i)) (pack.body i) (r.Y i) :=
  ⟨i,rfl,rfl,rfl,rfl,rfl⟩

theorem only_at (i : Fin r.visible) (u : B) (v : Word Bool a → F)
    (h : ask pack pack.tree pack.root (route (r.addr i)) u v) :
    u = pack.body i ∧ v = r.Y i := by
  obtain ⟨j,_,_,hj,hu,hv⟩ := h
  obtain rfl := r.addr.injective (injective hj)
  exact ⟨hu.symm,hv.symm⟩

variable {M : ℕ} (log : Fin M → Entry S B digest) (slot : B → Bool → digest)
  (decode : S → List Bool → B → Option (Word Bool a → F))

def authenticated : Prop :=
  ∀ s d p u v, ask pack s d p u v →
    Path log slot M (s,[]) d p u ∧ decode s p u = some v

theorem auth_iff : authenticated pack log slot decode ↔
    ∀ i, Path log slot M (pack.tree,[]) pack.root (route (r.addr i)) (pack.body i) ∧
      decode pack.tree (route (r.addr i)) (pack.body i) = some (r.Y i) := by
  constructor
  · exact fun h i => h _ _ _ _ _ (requested pack i)
  · rintro h _ _ _ _ _ ⟨i,rfl,rfl,rfl,rfl,rfl⟩
    exact h i

variable [DecidableEq S] (birth : S → digest → ℕ)

/-- The extractor reads only the prefix preceding the root registration. -/
def table (j : Fin 65536) : Option (Word Bool a → F) :=
  frozen log slot birth (decode pack.tree (route j)) pack.tree pack.root (route j)

theorem agree (ok : ¬Bad log slot birth) (ha : authenticated pack log slot decode)
    (i : Fin r.visible) :
    table pack log slot decode birth (r.addr i) = some (r.Y i) := by
  obtain ⟨hp,hd⟩ := (auth_iff pack log slot decode).mp ha i
  exact (freeze log slot birth _ _ _ _ _ _ hp hd).resolve_right ok

/-- No claim is made that a subset of authenticated openings enumerates
the complete frozen table. The converse implication requires coverage. -/
theorem pinned (ok : ¬Bad log slot birth) (ha : authenticated pack log slot decode)
    (cover : ∀ j y, table pack log slot decode birth j = some y → ∃ i, r.addr i = j) :
    RootBinding.pinned (fun j => HeadRead.project F r.width (G j))
      (table pack log slot decode birth) T r.z r.v (HeadRead.read r) := by
  refine ⟨rfl,rfl,rfl,r.addr,fun _ => rfl,?_⟩
  intro j y
  constructor
  · intro h
    obtain ⟨i,rfl⟩ := cover j y h
    exact ⟨i,rfl,Option.some.inj ((agree pack log slot decode birth ok ha i).symm.trans h)⟩
  · rintro ⟨i,rfl,rfl⟩
    exact agree pack log slot decode birth ok ha i

end CST2.HeadAuth
#print axioms CST2.HeadAuth.length_bits
#print axioms CST2.HeadAuth.inject_bits
#print axioms CST2.HeadAuth.depth
#print axioms CST2.HeadAuth.injective
#print axioms CST2.HeadAuth.requested
#print axioms CST2.HeadAuth.only_at
#print axioms CST2.HeadAuth.auth_iff
#print axioms CST2.HeadAuth.agree
#print axioms CST2.HeadAuth.pinned
