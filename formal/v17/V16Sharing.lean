import V16Index

/-! A sufficient and necessary consistency test for shared descriptions.
Descriptions may be reported by different openings and need not be
reported on all paths. Their union over the missing coordinate produces
a single index before the answer is used. -/
open scoped Classical
noncomputable section
namespace CST2.V16Sharing
open V16Index FreshOrder GatePath TapeFees
set_option maxHeartbeats 2200000

variable {J P S : Type} [DecidableEq J] {Y : J → Type} [∀ j, Fintype (Y j)]
    {p : ℕ} {D : Codec P Y}

structure Reports (D : Codec P Y) (p : ℕ) where
  prime : p = 2013265921 ∨ p = 2130706433
  rates : ∀ a, D.rate a ∈ HybridLocal.etas p .hybrid
  posts : (∀ j, Y j) → ∀ k, (Y k → Prop) → Prop

variable (r : Reports D p)

def consistent : Prop :=
  ∀ w v k f g, others k w = others k v → r.posts w k f → r.posts v k g → f = g

def build : Index D p where
  prime := r.prime
  rates := r.rates
  test k o y := ∃ v f, others k v = o ∧ r.posts v k f ∧ f y

def agrees (d : Index D p) : Prop :=
  ∀ w k f, r.posts w k f → d.test k (others k w) = f

omit [DecidableEq J] [∀ j, Fintype (Y j)] in
theorem merge (h : consistent r) : agrees r (build r) := by
  intro w k f hf
  funext y
  apply propext
  constructor
  · rintro ⟨v,g,ho,hg,hy⟩
    rw [← h v w k g f ho hg hf]
    exact hy
  · exact fun hy => ⟨w,f,rfl,hf,hy⟩

omit [DecidableEq J] [∀ j, Fintype (Y j)] in
theorem criterion : consistent r ↔ ∃ d, agrees r d := by
  constructor
  · exact fun h => ⟨build r,merge r h⟩
  · rintro ⟨d,h⟩ w v k f g he hf hg
    rw [← h w k f hf, ← h v k g hg, he]

omit [∀ j, Fintype (Y j)] in
theorem read (M : Machine Y S) (s : S) (t : ℕ) (w : ∀ j, Y j) (k : J)
    (h : consistent r) (ha : V16Menu.available M s (D:=D) t w k)
    {A : Type} [Fintype A] (f : Fee A) {n : ℕ} (hn : 0 < n)
    (e : Y k ≃ A × Fin n)
    (posted : r.posts w k (fun y => f.test (e y).1)) :
    At M s (build r) t w (V16Menu.cap D p k) f (e (w k)).1 :=
  ⟨k,ha,rfl,n,hn,e,rfl,merge r h w k _ posted⟩

end CST2.V16Sharing
