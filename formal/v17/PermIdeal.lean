import PermCompile

/-! B.4 for an arbitrary finite two-way query program with adaptive
common coins. The true experiment begins with a uniform permutation.
The same finite simulated sample controls the terminal output and the
number of distinct permutation assignments. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.PermIdeal
open OnlineLoss OnlineCells PermLog PermStrategy PermProgram PermCompletion PermCompile
set_option maxHeartbeats 4400000
set_option maxRecDepth 6000

variable {W R D : Type} [Fintype R] [Fintype D] [Zero R] [Zero D]
    {t : ℕ} (mix : R → R ≃ R)
    (hr : Fintype.card R = 2^1344) (hd : Fintype.card D = 2^256) (ht : t ≤ 2^128)

include hr hd ht in
theorem compile (c : Program (R × D) W) (G : Log R D) (hg : Good mix G) :
    Compiles mix t G c := by
  induction c generalizing G with
  | done w => exact constant w (fun π f => by rw [pay,fixed,expect])
  | coin k next ih => exact common k next (fun a => ih a G hg)
  | ask x cut next ih =>
    by_cases hx : known G x
    · obtain ⟨e,he,eq⟩ := mem_image.mp hx
      apply replay _ (ih e.2 G hg)
      intro π hπ f
      have hπx : π x = e.2 := (congrArg π eq.symm).trans (mem_pool.mp hπ e he)
      rw [pay,fixed,ite_eq_left hx,hπx]
      rfl
    by_cases hp : G.card < t
    · refine fresh hp (PermOnline.forward hr hd hp ht hg x) (fun π => π x)
        (fun y => insert (x,y) G) next (fun y => PermCompletion.forward hx y)
        ?_ ?_ ?_ (fun _ b => .ask hr hd hp ht hg hx b)
      · intro y
        ext π
        simp only [child,mem_filter,mem_pool,forall_mem_insert,and_comm]
      · intro π f
        rw [pay,fixed,ite_eq_right hx,ite_eq_left hp]
        rfl
      · intro y hy
        have h := (PermOnline.forward_ok hr hd hp ht hg hx hy).1
        have hn : (x,y) ∉ G := fun he => hx (mem_image.mpr ⟨(x,y),he,rfl⟩)
        exact ⟨ih y _ h,card_insert_of_notMem hn⟩
    exact constant cut (fun π f => by rw [pay,fixed,ite_eq_right hx,ite_eq_right hp,expect])
  | invert y cut next ih =>
    by_cases hy : seen G y
    · obtain ⟨e,he,eq⟩ := mem_image.mp hy
      apply replay _ (ih e.1 G hg)
      intro π hπ f
      have hπy : π.symm y = e.1 := (π.symm_apply_eq).mpr (eq.symm.trans (mem_pool.mp hπ e he).symm)
      rw [pay,fixed,ite_eq_left hy,hπy]
      rfl
    by_cases hp : G.card < t
    · refine fresh hp (PermOnline.backward hr hd hp ht hg) (fun π => π.symm y)
        (fun x => insert (x,y) G) next (fun x => PermInverse.inverse hy x)
        ?_ ?_ ?_ (fun _ b => .invert hr hd hp ht hg hy b)
      · intro x
        ext π
        simp only [child,mem_filter,mem_pool,forall_mem_insert,Equiv.symm_apply_eq]
        simp only [eq_comm,and_comm]
      · intro π f
        rw [pay,fixed,ite_eq_right hy,ite_eq_left hp]
        rfl
      · intro x hx
        have h := (PermOnline.backward_ok hr hd hp ht hg hy hx).1
        have hn : (x,y) ∉ G := fun he => hy (mem_image.mpr ⟨(x,y),he,rfl⟩)
        exact ⟨ih x _ h,card_insert_of_notMem hn⟩
    exact constant cut (fun π f => by rw [pay,fixed,ite_eq_right hy,ite_eq_right hp,expect])

include hr hd ht in
theorem exact_oracle (c : Program (R × D) W) :
    ∃ d : Exec W t 0, Legal mix (∅ : Log R D) d ∧
      ∀ bad : W → Prop, probability t c bad = realProb d bad := by
  obtain ⟨d,l,e⟩ := compile mix hr hd ht c ∅ (initial mix)
  refine ⟨d,l,?_⟩
  intro bad
  have h := e (fun w => if bad w then 1 else 0)
  have hu : pool (∅ : Log R D) = univ := by ext π; simp [mem_pool]
  rw [hu,card_univ] at h
  unfold probability
  apply (div_eq_iff (Nat.cast_pos.mpr Fintype.card_pos : (0:ℚ) <
    Fintype.card (Equiv.Perm (R × D))).ne').mpr
  rw [mul_comm]
  exact h.symm

include hr hd ht in
theorem online [Nonempty W] (c : Program (R × D) W) :
    ∃ d : Exec W t 0, ∃ n : ℕ, 0 < n ∧ ∃ out : Fin n → W, ∃ logs : Fin n → Log R D,
      PermCells.Nodes mix out (fun u => (logs u).card) logs ∅ d univ ∧
      (∀ u, PermSteps.Later mix ∅ (logs u)) ∧
      ∀ bad : W → Prop, probability t c bad ≤ ProductAverage.prob (fun u => bad (out u)) +
        (∑ u, WorkBudget.sponge t (logs u).card) / (n:ℚ) := by
  obtain ⟨d,l,e⟩ := exact_oracle mix hr hd ht c
  obtain ⟨n,hn,out,logs,h,_,endLog,cost⟩ := PermGlobal.uniform l
  exact ⟨d,n,hn,out,logs,h,endLog,fun bad => (e bad).trans_le (cost bad)⟩

end CST2.PermIdeal
#print axioms CST2.PermIdeal.compile
#print axioms CST2.PermIdeal.exact_oracle
#print axioms CST2.PermIdeal.online
