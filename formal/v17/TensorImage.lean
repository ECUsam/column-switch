import TensorGate
import TensorBranch

/-! Actual recursive tensor encoder. Before a second subtree is
entered, the first subtree has been revealed in its entirety. The
vanishing of its output differences forces all its input differences
to vanish. Partial revelation in the active subtree is recursive. -/
open scoped Classical
noncomputable section
namespace CST2.TensorImage
open Tensor TensorMask TensorGate
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] {n : ℕ}

def child (x : Word Bool (n+1) → V) (b : Bool) (j : Word Bool n) :=
  gate b (x (false,j)) (x (true,j))

def encode : {n : ℕ} → (Word Bool n → V) → Word Bool n → V
  | 0 => fun x _ => x ()
  | n+1 => fun x (a : Bool × Word Bool n) => encode (child x a.1) a.2

def earlier : {n : ℕ} → Word Bool n → Word Bool n → Word Bool n → Prop
  | 0 => fun _ _ _ => False
  | n+1 => fun (s a i : Bool × Word Bool n) =>
    (i.1 = s.1 ∧ a.1 ≠ s.1) ∨ (i.1 = a.1 ∧ earlier s.2 a.2 i.2)

def silent (s a : Word Bool n) (x : Word Bool n → V) :=
  ∀ i, earlier s a i → encode x i = 0

theorem sub (x y : Word Bool n → V) (a : Word Bool n) :
    encode (x-y) a = encode x a - encode y a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,i⟩ := a
    have h : child (x-y) b = child x b - child y b := funext fun j => difference b _ _ _ _
    change encode (child (x-y) b) i = _
    rw [h,ih]
    rfl

theorem vanish (x : Word Bool n → V) :
    (∀ i, encode x i = 0) ↔ ∀ j, x j = 0 := by
  induction n with
  | zero =>
    constructor
    · intro h j
      cases j
      exact h ()
    · exact fun h _ => h ()
  | succ n ih =>
    constructor
    · intro h j
      obtain ⟨b,k⟩ := j
      have left := (ih (child x false)).mp (fun i => h (false,i)) k
      have right := (ih (child x true)).mp (fun i => h (true,i)) k
      have e := recover (x (false,k)) (x (true,k))
      change gate false _ _ = 0 at left
      change gate true _ _ = 0 at right
      dsimp only at e
      rw [left,right] at e
      cases b
      · simpa using (congrArg Prod.fst e).symm
      · simpa using (congrArg Prod.snd e).symm
    · intro h i
      obtain ⟨b,k⟩ := i
      exact (ih (child x b)).mpr (by intro j; unfold child; rw [h (false,j),h (true,j)]; simp [gate]) k

theorem silent_step (x : Word Bool (n+1) → V) (s a : Bool) (w v : Word Bool n) :
    silent (n:=n+1) (s,w) (a,v) x ↔
      (∀ j, a ≠ s → child x s j = 0) ∧ silent w v (child x a) := by
  constructor
  · intro h
    exact ⟨fun j e => (vanish (child x s)).mp (fun k => h (s,k) (.inl ⟨rfl,e⟩)) j,
      fun j e => h (a,j) (.inr ⟨rfl,e⟩)⟩
  · rintro ⟨h,g⟩ ⟨b,j⟩ e
    change (b = s ∧ a ≠ s) ∨ (b = a ∧ earlier w v j) at e
    rcases e with ⟨rfl,l⟩|⟨rfl,l⟩
    · exact (vanish (child x b)).mpr (fun i => h i l) j
    · exact g j l

theorem image (odd : (2:F) ≠ 0) (U : Word Bool n → Submodule F V)
    (a s : Word Bool n) (z : V) :
    (∃ x : Word Bool n → V, (∀ j, x j ∈ U j) ∧ silent s a x ∧ encode x a = z)
      ↔ z ∈ direction U a s := by
  induction n generalizing z with
  | zero =>
    constructor
    · rintro ⟨x,h,_,rfl⟩
      exact h ()
    · intro h
      exact ⟨fun _ => z,fun j => by cases j; exact h,fun _ e => False.elim e,rfl⟩
  | succ n ih =>
    obtain ⟨a,v⟩ := a
    obtain ⟨s,w⟩ := s
    rw [step,← ih]
    constructor
    · rintro ⟨x,h,sil,e⟩
      obtain ⟨l,r⟩ := (silent_step x s a w v).mp sil
      refine ⟨child x a,fun j => ?_,r,e⟩
      exact (local_image odd (U (false,j)) (U (true,j)) a s _).mp
        ⟨_,h (false,j),_,h (true,j),l j,rfl⟩
    · rintro ⟨y,h,sil,e⟩
      have coords := fun j =>
        (local_image odd (U (false,j)) (U (true,j)) a s (y j)).mpr (h j)
      choose l hl r hr ok using coords
      let x : Word Bool (n+1) → V := fun (j : Bool × Word Bool n) =>
        if j.1 then r j.2 else l j.2
      have eq : child x a = y := funext fun j => (ok j).2
      refine ⟨x,?_,(silent_step x s a w v).mpr ⟨fun j => (ok j).1,eq.symm ▸ sil⟩,?_⟩
      · rintro ⟨b,j⟩
        cases b
        · exact hl j
        · exact hr j
      · change encode (child x a) v = z
        rw [eq,e]

end CST2.TensorImage
#print axioms CST2.TensorImage.sub
#print axioms CST2.TensorImage.vanish
#print axioms CST2.TensorImage.silent_step
#print axioms CST2.TensorImage.image
