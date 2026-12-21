import V17RankCore
import V16Lists

/-! A fixed assignment of distinct rows to pairs of labels. Translation
by the first message leaves only k times l unknowns for l+1 labels.
Every equation reads one independent tap without using its coefficient. -/
open Finset Module Function
open scoped Classical
noncomputable section
namespace CST2.V17Rank
open V17RankCore V16Tail MotherRoot ProductAverage
set_option maxHeartbeats 2900000
set_option maxRecDepth 7500

variable {F : Type} {n k d l : ℕ} {S : Finset (Fin n)}

def shuffle (i : S × Fin d) (z : Fin n × Tape F n d) : Fin n × Tape F n d :=
  ((z.2 i.1.val).1 i.2,
   update z.2 i.1.val (update (z.2 i.1.val).1 i.2 z.1, (z.2 i.1.val).2))

theorem invol (i : S × Fin d) : Involutive (shuffle (F:=F) i) := by
  rintro ⟨a,w⟩
  simp [shuffle]

def source (S : Finset (Fin n)) : Draw (Tape F n d) (S × Fin d) (Fin n) where
  read w i := (w i.1.val).1 i.2
  swap i := ⟨shuffle i,shuffle i,invol i,invol i⟩
  same i a w := by
    change ((shuffle i (a,w)).2 i.1.val).1 i.2 = a
    simp [shuffle]
  other := by
    rintro ⟨i,t⟩ ⟨j,u⟩ h a w
    change ((shuffle (S:=S) (⟨i,t⟩ : S × Fin d) (a,w)).2 j.val).1 u = (w j.val).1 u
    by_cases hj : j = i
    · subst j
      have hu : u ≠ t := fun e => h (congrArg (Prod.mk i) e)
      simp [shuffle,update_of_ne hu]
    · have hn : j.val ≠ i.val := fun he => hj (Subtype.ext he)
      simp [shuffle,update_of_ne hn]

variable [Field F]

abbrev Domain (F : Type) (l k : ℕ) := Fin l × Fin k → F

def msg (m : Domain F l k) (i : Fin (l+1)) : Fin k → F :=
  Fin.cases 0 (fun a j => m (a,j)) i

def good (m : Domain F l k) := Injective (msg m)

def shift (f : Fin (l+1) ↪ (Fin k → F)) : Domain F l k :=
  fun j => f j.1.succ j.2 - f 0 j.2

theorem translated (f : Fin (l+1) ↪ (Fin k → F)) (i : Fin (l+1)) :
    msg (shift f) i = f i - f 0 := by
  cases i using Fin.cases
  · simp [msg]
  · rfl

theorem distinct (f : Fin (l+1) ↪ (Fin k → F)) : good (shift f) := by
  intro i j heq
  rw [translated,translated] at heq
  exact f.injective (sub_left_inj.mp heq)

def label (i : Fin (l+1)) : Domain F l k →ₗ[F] (Fin k → F) where
  toFun m := msg m i
  map_add' _ _ := by funext j; cases i using Fin.cases <;> simp [msg]
  map_smul' _ _ := by funext j; cases i using Fin.cases <;> simp [msg]

def evaluate (a : F) : (Fin k → F) →ₗ[F] F where
  toFun m := row a m
  map_add' _ _ := by simp [row,mul_add,sum_add_distrib]
  map_smul' c x := by simp [row,Finset.mul_sum,mul_left_comm]

def kernel (x : Fin n → F) (a b : S → Fin (l+1)) (i : S × Fin d) (u : Fin n) :
    Submodule F (Domain F l k) :=
  LinearMap.ker ((evaluate (x u)).comp (label (a i.1) - label (b i.1)))

theorem test (x : Fin n → F) (a b : S → Fin (l+1)) (i : S × Fin d)
    (m : Domain F l k) (u : Fin n) :
    m ∈ kernel x a b i u ↔ row (x u) (msg m (a i.1) - msg m (b i.1)) = 0 := Iff.rfl

theorem small [NeZero n] (x : Fin n → F) (hx : Injective x)
    (a b : S → Fin (l+1)) (hd : ∀ i, a i ≠ b i) (i : S × Fin d)
    (m : Domain F l k) (hm : good m) :
    prob (fun u => m ∈ kernel x a b i u) ≤ ((k-1:ℕ):ℚ)/n := by
  have hne := sub_ne_zero.mpr (hm.ne (hd i.1))
  rw [prob,Fintype.card_fin]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (MotherRoot.zeros x hx _ hne))
    (Nat.cast_nonneg _)

variable [Fintype F] [NeZero n]

theorem prob_mono {Ω : Type} [Fintype Ω] {A B : Ω → Prop} (hb : ∀ w, A w → B w) :
    prob A ≤ prob B := by
  unfold prob
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  exact card_le_card fun w hw => mem_filter.mpr ⟨mem_univ _,hb w (mem_filter.mp hw).2⟩

theorem fixed (x : Fin n → F) (hx : Function.Injective x) (S : Finset (Fin n))
    (a b : S → Fin (l+1)) (hd : ∀ i, a i ≠ b i) (t : ℚ) (ht : 0 < t) (hu : t ≤ 1) :
    ProductAverage.prob (fun w : V16Tail.Tape F n d => ∃ m : Fin (l+1) ↪ (Fin k → F),
      ∀ i : S, V16Lists.project x w i.val (m (a i)) = V16Lists.project x w i.val (m (b i))) ≤
      (((k-1:ℕ):ℚ)/n + (1 - ((k-1:ℕ):ℚ)/n)*t)^(S.card*d) / t^(k*l) := by
  have h := dimension (source (F:=F) (d:=d) S) (kernel (k:=k) x a b) good
    univ ⊤ (((k-1:ℕ):ℚ)/n) t (by positivity) ht hu (small x hx a b hd)
  rw [card_univ,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,
    finrank_top,finrank_pi,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    Nat.mul_comm l k] at h
  refine le_trans ?_ h
  apply prob_mono
  rintro w ⟨f,hf⟩
  refine ⟨shift f,Submodule.mem_top,distinct f,?_⟩
  rintro ⟨i,j⟩ _
  rw [test,translated,translated,sub_sub_sub_cancel_right]
  change evaluate (x ((w i.val).1 j)) (f (a i) - f (b i)) = 0
  rw [map_sub,sub_eq_zero]
  exact congrFun (hf i) j

end CST2.V17Rank
