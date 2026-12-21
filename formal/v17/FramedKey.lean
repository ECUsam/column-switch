import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic

/-! Appendix B.4. Domain block and canonical absorption frames.
The three 32-byte constants are fixed and distinct as in the paper.
The payload bound rules out truncation by the 64-bit length field. -/
namespace CST2.FramedKey
abbrev Byte := Fin 256

def le : ℕ → ℕ → List Byte
  | 0, _ => []
  | n+1, x => ⟨x%256, Nat.mod_lt _ (by decide)⟩ :: le n (x/256)

def readLE : List Byte → ℕ
  | [] => 0
  | x :: xs => x.val + 256 * readLE xs

theorem le_length (n x : ℕ) : (le n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [le,ih]

theorem read_le (n x : ℕ) (h : x < 256^n) : readLE (le n x) = x := by
  induction n generalizing x with
  | zero =>
    simp only [Nat.pow_zero] at h
    exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)).symm
  | succ n ih =>
    have h' : x/256 < 256^n := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr
      simpa [Nat.pow_succ] using h
    simpa only [le,readLE,ih _ h'] using Nat.mod_add_div x 256

theorem le_inj {n x y : ℕ} (hx : x < 256^n) (hy : y < 256^n)
    (h : le n x = le n y) : x = y :=
  (read_le n x hx).symm.trans ((congrArg readLE h).trans (read_le n y hy))

inductive Domain where
  | setup
  | anchor
  | opening
deriving DecidableEq

structure Label where
  constant : Domain → Fin (256^32)
  distinct : Function.Injective constant

structure Frame where
  tag : Byte
  body : List Byte
  short : body.length < 256^8

def bytes (x : Frame) : List Byte :=
  x.tag :: (le 8 x.body.length ++ x.body)

theorem separate {x y : Frame} {xs ys : List Byte}
    (h : bytes x ++ xs = bytes y ++ ys) : x = y ∧ xs = ys := by
  simp only [bytes,List.cons_append,List.append_assoc,List.cons.injEq] at h
  obtain ⟨hl,ht⟩ := List.append_inj h.2
    ((le_length 8 _).trans (le_length 8 _).symm)
  obtain ⟨hb,hs⟩ := List.append_inj ht (le_inj x.short y.short hl)
  exact ⟨by cases x; cases y; simp_all, hs⟩

def frames : List Frame → List Byte
  | [] => []
  | x :: xs => bytes x ++ frames xs

theorem frames_inj : Function.Injective frames := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons y ys => simp [frames, bytes] at h
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => simp [frames, bytes] at h
    | cons y ys =>
      obtain ⟨ha,hb⟩ := separate (x:=x) (y:=y) (xs:=frames xs) (ys:=frames ys) h
      exact congr (congrArg List.cons ha) (ih hb)

abbrev Key := Domain × List Frame

def header (l : Label) (d : Domain) : List Byte :=
  le 32 (l.constant d).val ++ List.replicate 136 0

theorem header_length (l : Label) (d : Domain) : (header l d).length = 168 := by
  simp [header,le_length]

def encode (l : Label) (k : Key) : List Byte := header l k.1 ++ frames k.2

theorem encode_inj (l : Label) : Function.Injective (encode l) := by
  intro k k' h
  unfold encode at h
  obtain ⟨h₁,h₂⟩ := List.append_inj h ((header_length l _).trans (header_length l _).symm)
  refine Prod.ext (l.distinct (Fin.ext ?_)) (frames_inj h₂)
  exact le_inj (l.constant _).isLt (l.constant _).isLt (List.append_cancel_right h₁)

/-- On reversed paths, trailing zero blocks precede a nonzero head.
The two zero counts and the entire remaining lists are determined. -/
theorem zeros {R : Type} [Zero R] {a b : R} (ha : a ≠ 0) (hb : b ≠ 0)
    (xs ys : List R) (i j : ℕ)
    (eq : List.replicate i 0 ++ a :: xs = List.replicate j 0 ++ b :: ys) :
    i = j ∧ a :: xs = b :: ys := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact ⟨rfl,eq⟩
    | succ j => simp [List.replicate_succ,ha] at eq
  | succ i ih =>
    cases j with
    | zero => simp [List.replicate_succ,Ne.symm hb] at eq
    | succ j =>
      simp only [List.replicate_succ,List.cons_append,List.cons.injEq,true_and] at eq
      exact ⟨congrArg Nat.succ (ih j eq).1, (ih j eq).2⟩

theorem squeeze_inj {R K : Type} [Zero R] (padded : K → List R)
    (head : ∀ k, ∃ a xs, a ≠ 0 ∧ padded k = a :: xs)
    (inj : Function.Injective padded) :
    Function.Injective (fun x : K × ℕ => List.replicate x.2 (0 : R) ++ padded x.1) := by
  rintro ⟨k,i⟩ ⟨l,j⟩ h
  obtain ⟨a,xs,ha,hx⟩ := head k
  obtain ⟨b,ys,hb,hy⟩ := head l
  change List.replicate i 0 ++ padded k = List.replicate j 0 ++ padded l at h
  rw [hx,hy] at h
  obtain ⟨he,ht⟩ := zeros ha hb xs ys i j h
  exact Prod.ext (inj (hx.trans (ht.trans hy.symm))) he

end CST2.FramedKey
#print axioms CST2.FramedKey.le_length
#print axioms CST2.FramedKey.read_le
#print axioms CST2.FramedKey.le_inj
#print axioms CST2.FramedKey.separate
#print axioms CST2.FramedKey.frames_inj
#print axioms CST2.FramedKey.header_length
#print axioms CST2.FramedKey.encode_inj
#print axioms CST2.FramedKey.zeros
#print axioms CST2.FramedKey.squeeze_inj
