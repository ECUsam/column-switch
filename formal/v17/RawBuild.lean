import RawTrace

/-! Compile one local transcript at a time, preserving the actual
sample cells. Empty simulated cells use the true continuation. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.RawBuild
open OnlineCells OnlineLoss PermLog PermProgram PermCells PermCompile PermCompletion
set_option maxHeartbeats 3300000
set_option maxRecDepth 6800

variable {Ω W R D : Type} [Fintype R] [Fintype D] [Zero R] [Zero D]
  {t p : ℕ} {mix : R → R ≃ R} {G : Log R D} {s : Finset Ω}
  {out : Ω → W} {logs : Ω → Log R D}
open RawTrace

theorem shared {X : Type} [Fintype X] {k : Law X} {next : X → Program (R × D) W}
    (ans : Ω → X) (law : splitLaw s ans k)
    (h : ∀ a, (child s ans a).Nonempty → Builds mix t out logs G (next a) (child s ans a)) :
    Builds mix t out logs G (.coin k next) s := by
  choose d ok using fun a => RawTrace.select (h a) (fun _ => rfl)
  refine ⟨.same k d,.same ans law (fun a => (ok a).1),?_⟩
  intro f
  simp only [expect,weighted,pay,fixed]
  rw [mul_sum,sum_comm (s:=pool G)]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_left_comm,← mul_sum]
  exact congrArg (k.mass a * ·) ((ok a).2 f)

theorem edge {c : Program (R × D) W} (hp : G.card < t)
    (st : Step (R × D) t G.card) (answer : Equiv.Perm (R × D) → R × D)
    (g : R × D → Log R D) (next : R × D → Program (R × D) W)
    (law : splitLaw (pool G) answer st.actual)
    (cell : ∀ a, child (pool G) answer a = pool (g a))
    (jump : ∀ π f, pay t c G π f = pay t (next (answer π)) (g (answer π)) π f)
    (ans : Ω → R × D)
    (size : ∀ a, (g a).card = G.card + 1)
    (prior : ∀ a, (child s ans a).Nonempty →
      Builds mix t out logs (g a) (next a) (child s ans a))
    (make : ∀ d : R × D → Exec W t (G.card+1),
      (∀ a, (child s ans a).Nonempty →
        Nodes mix out (fun u => (logs u).card) logs (g a) (d a) (child s ans a)) →
      Nodes mix out (fun u => (logs u).card) logs G (.fresh hp st d) s) :
    Builds mix t out logs G c s := by
  choose d ok using fun a => RawTrace.select (prior a) (fun _ => size a)
  refine ⟨.fresh hp st d,make d (fun a => (ok a).1),?_⟩
  intro f
  rw [expect,ite_eq_left (show true = true from rfl)]
  refine disintegrate law _ _ ?_
  intro a
  rw [cell,(ok a).2 f]
  apply sum_congr rfl
  intro π hπ
  rw [← cell] at hπ
  rw [jump,output_eq hπ]

theorem compile {c : Program (R × D) W} (h : Run mix t out logs G c s) :
    Builds mix t out logs G c s := by
  induction h with
  | done emit => exact RawTrace.emit emit (fun π f => by rw [pay,fixed,expect])
  | coin ans law _ ih => exact shared ans law ih
  | @replay G s x y cut next e _ ih =>
    apply again ih
    intro π hπ f
    have hx : known G x := mem_image.mpr ⟨(x,y),e,rfl⟩
    have eq : π x = y := mem_pool.mp hπ _ e
    rw [pay,fixed,ite_eq_left hx,eq]
    rfl
  | @reverse G s x y cut next e _ ih =>
    apply again ih
    intro π hπ f
    have hy : seen G y := mem_image.mpr ⟨(x,y),e,rfl⟩
    have eq : π.symm y = x := (π.symm_apply_eq).mpr (mem_pool.mp hπ _ e).symm
    rw [pay,fixed,ite_eq_left hy,eq]
    rfl
  | capped hx hp emit =>
    exact RawTrace.emit emit (fun π f => by rw [pay,fixed,ite_eq_right hx,ite_eq_right (not_lt.mpr hp),expect])
  | limited hy hp emit =>
    exact RawTrace.emit emit (fun π f => by rw [pay,fixed,ite_eq_right hy,ite_eq_right (not_lt.mpr hp),expect])
  | @ask G s x cut next hr hd hp ht hg hx ans law _ ih =>
    refine edge hp (PermOnline.forward hr hd hp ht hg x) (fun π => π x)
      (fun y => insert (x,y) G) next (fun y => PermCompletion.forward hx y)
      ?_ ?_ ans ?_ ih (fun _ b => .ask hr hd hp ht hg hx ans law b)
    · intro y
      ext π
      simp only [child,mem_filter,mem_pool,forall_mem_insert,and_comm]
    · intro π f
      rw [pay,fixed,ite_eq_right hx,ite_eq_left hp]
      rfl
    · intro y
      exact card_insert_of_notMem (fun he => hx (mem_image.mpr ⟨(x,y),he,rfl⟩))
  | @invert G s y cut next hr hd hp ht hg hy ans law _ ih =>
    refine edge hp (PermOnline.backward hr hd hp ht hg) (fun π => π.symm y)
      (fun x => insert (x,y) G) next (fun x => PermInverse.inverse hy x)
      ?_ ?_ ans ?_ ih (fun _ b => .invert hr hd hp ht hg hy ans law b)
    · intro x
      ext π
      simp only [child,mem_filter,mem_pool,forall_mem_insert,Equiv.symm_apply_eq]
      simp only [eq_comm,and_comm]
    · intro π f
      rw [pay,fixed,ite_eq_right hy,ite_eq_left hp]
      rfl
    · intro x
      exact card_insert_of_notMem (fun he => hy (mem_image.mpr ⟨(x,y),he,rfl⟩))

theorem joint [Fintype Ω] {c : Program (R × D) W} (h : Run mix t out logs ∅ c univ) :
    ∃ d : Exec W t 0, Nodes mix out (fun u => (logs u).card) logs ∅ d univ ∧
      ∀ bad : W → Prop, PermBridge.mass t c bad = realProb d bad := by
  obtain ⟨d,l,e⟩ := compile h
  refine ⟨d,l,?_⟩
  intro bad
  have a := e (fun w => if bad w then 1 else 0)
  have hu : pool (∅ : Log R D) = univ := by ext π; simp [mem_pool]
  rw [hu,card_univ] at a
  unfold PermBridge.mass probability
  apply (div_eq_iff (Nat.cast_pos.mpr Fintype.card_pos : (0:ℚ) <
    Fintype.card (Equiv.Perm (R × D))).ne').mpr
  rw [mul_comm]
  exact a.symm

end CST2.RawBuild
#print axioms CST2.RawBuild.shared
#print axioms CST2.RawBuild.edge
#print axioms CST2.RawBuild.compile
#print axioms CST2.RawBuild.joint
