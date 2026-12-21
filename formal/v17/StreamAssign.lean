import StreamDraw

/-! Appendix B.4. Adaptive assignment and persistence on the reachable
paths of a log. The cell may be any event depending on the private coins
and the slots reached so far. No future slot is needed to choose the
answer. Conditioning on a child preserves the same invariant. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.StreamAssign
open StreamCell StreamDraw OnlineCells PermTape PermOnline PermLog
set_option maxHeartbeats 2200000
set_option maxRecDepth 5400

variable {I R D U : Type} [Zero R] [Zero D] [Fintype D]
  {mix : R → R ≃ R} {path : I → List R} {G H : Log R D}
  {s : Finset (World I R D U)} {x y : R × D} {i : I}

def assigned (mix : R → R ≃ R) (path : I → List R) (G : Log R D) (i : I) :=
  ∃ z, Trace mix G z (path i)

structure Record (mix : R → R ≃ R) (path : I → List R) (G : Log R D)
    (s : Finset (World I R D U)) : Prop where
  history : Based (assigned mix path G) s
  fixed : ∀ j z, Trace mix G z (path j) → ∀ w ∈ s, z.1 = (w.1 j).1

theorem empty [Fintype I] [Fintype U] [Fintype R] (nz : ∀ j, path j ≠ []) :
    Record mix path (∅ : Log R D) (univ : Finset (World I R D U)) := by
  refine ⟨fun _ _ v _ _ => mem_univ v,?_⟩
  intro j z seen
  have bad : ∀ {p}, Trace mix (∅ : Log R D) z p → p = [] := by
    intro p h
    cases h with
    | start => rfl
    | step _ edge => simp at edge
  exact (nz j (bad seen)).elim

omit [Fintype D] in
theorem live (hit : Last mix G x (path i)) : Reach mix G x.2 := by
  obtain ⟨a,_,p,h,_,_⟩ := hit
  exact ⟨a,p,h⟩

omit [Fintype D] in
theorem now (hit : Last mix G x (path i)) (he : (x,y) ∈ H) (sub : G ⊆ H) :
    Trace mix H y (path i) := by
  obtain ⟨a,b,p,t,e,q⟩ := hit
  rw [q]
  apply Trace.step (mono mix sub t)
  rw [e]
  exact he

theorem unseen (hg : Good mix G) (hx : x ∉ G.image Prod.fst)
    (hit : Last mix G x (path i)) : ¬ assigned mix path G i := by
  rintro ⟨z,t⟩
  obtain ⟨a,b,q,h,e,p⟩ := hit
  rw [p] at t
  cases t with
  | step ht edge =>
    have eq := PermSteps.same_end mix hg ht h
    obtain ⟨ha,hd⟩ := Prod.mk.inj eq
    apply hx
    refine mem_image.mpr ⟨_,edge,?_⟩
    exact Prod.ext ((congrArg (fun a => mix a b) ha).trans e) hd

theorem separate (rec : Record mix path G s) (hg : Good mix G)
    (hx : x ∉ G.image Prod.fst) (hit : Last mix G x (path i)) : Free s i :=
  unused rec.history (unseen hg hx hit)

omit [Zero R] [Zero D] [Fintype D] in
theorem branch {A B : Type} {s : Finset A} {f : A → B} {b : B} {a : A}
    (ha : a ∈ child s f b) : a ∈ s ∧ f a = b := mem_filter.mp ha

theorem advance (rec : Record mix path G s) (inj : Function.Injective path)
    (hg : Good mix G) (hit : Last mix G x (path i))
    (f : Slot R D → R × D) (hrate : ∀ a, (f a).1 = a.1)
    (safe : y.2 ∉ F mix G) :
    Record mix path (insert (x,y) G) (child s (fun w => f (readAt i w)) y) := by
  have sub : G ⊆ insert (x,y) G := subset_insert ..
  have here : assigned mix path (insert (x,y) G) i :=
    ⟨y,now hit (mem_insert_self ..) sub⟩
  refine ⟨extend rec.history (fun j h => ?_) here f y,?_⟩
  · obtain ⟨z,hz⟩ := h
    exact ⟨z,mono mix sub hz⟩
  · intro j z hz w hw
    obtain ⟨hw,he⟩ := branch hw
    rcases split_path mix (fun _ => safe) hz with old|⟨eq,_,last⟩
    · exact rec.fixed j z old w hw
    · have ej := inj (last_unique mix hg last hit)
      subst j
      exact (congrArg Prod.fst (eq.trans he.symm)).trans (hrate _)

/-- Private coins and draws that do not create a registered path
leave the record invariant. The log may also stay fixed. -/
theorem private_step {B : Type} (rec : Record mix path G s)
    (older : ∀ j z, Trace mix H z (path j) → Trace mix G z (path j))
    (sub : G ⊆ H) (f : U → B) (b : B) :
    Record mix path H (child s (fun w => f w.2) b) := by
  constructor
  · intro w hw v huv ha
    obtain ⟨hw,hb⟩ := mem_filter.mp hw
    refine mem_filter.mpr ⟨rec.history w hw v huv ?_,(congrArg f huv).symm.trans hb⟩
    rintro j ⟨z,hz⟩
    exact ha _ ⟨z,mono mix sub hz⟩
  · intro j z hz w hw
    exact rec.fixed j z (older j z hz) w (mem_filter.mp hw).1

variable [Fintype R] {t : ℕ} (hr : Fintype.card R = 2^1344)
  (hd : Fintype.card D = 2^256) (hp : G.card < t) (ht : t ≤ 2^128) (hg : Good mix G)

include hr hd hp ht hg in
def draw (i : I) (w : World I R D U) : R × D :=
  output (valid hr hd hp ht hg (right_card mix hg)) (readAt i w)

theorem law (rec : Record mix path G s) (hx : x ∉ G.image Prod.fst)
    (hit : Last mix G x (path i)) :
    splitLaw s (draw hr hd hp ht hg i) (forward hr hd hp ht hg x).model :=
  forward_live hr hd hp ht hg (live hit)
    (rows (valid hr hd hp ht hg (right_card mix hg)) (separate rec hg hx hit))

theorem continue_at (rec : Record mix path G s) (inj : Function.Injective path)
    (hx : x ∉ G.image Prod.fst) (hit : Last mix G x (path i))
    (occ : (child s (draw hr hd hp ht hg i) y).Nonempty) :
    PermSteps.Step mix G x y (insert (x,y) G) ∧
    Record mix path (insert (x,y) G) (child s (draw hr hd hp ht hg i) y) := by
  have pos := PermCells.positive (law hr hd hp ht hg rec hx hit) occ
  have safe := (forward_ok hr hd hp ht hg hx pos).2.2 (live hit)
  exact ⟨PermCells.forward_step hr hd hp ht hg hx pos,
    advance rec inj hg hit (output (valid hr hd hp ht hg (right_card mix hg)))
      (fun _ => rfl) safe⟩

/-- A registered address supplies the answer directly at a legal node.
The hypothesis on the continuation is required only at occupied children. -/
theorem node {W : Type} {out : World I R D U → W} {logs : World I R D U → Log R D}
    {P : World I R D U → ℕ} {next : R × D → OnlineLoss.Exec W t (G.card+1)}
    (rec : Record mix path G s) (inj : Function.Injective path)
    (hx : x ∉ G.image Prod.fst) (hit : Last mix G x (path i))
    (go : ∀ y, (child s (draw hr hd hp ht hg i) y).Nonempty →
      PermSteps.Step mix G x y (insert (x,y) G) →
      Record mix path (insert (x,y) G) (child s (draw hr hd hp ht hg i) y) →
      PermCells.Nodes mix out P logs (insert (x,y) G) (next y)
        (child s (draw hr hd hp ht hg i) y)) :
    PermCells.Nodes mix out P logs G
      (.fresh hp (forward hr hd hp ht hg x) next) s := by
  refine .ask hr hd hp ht hg hx _ (law hr hd hp ht hg rec hx hit) ?_
  intro y occ
  obtain ⟨step,childRec⟩ := continue_at hr hd hp ht hg rec inj hx hit occ
  exact go y occ step childRec

end CST2.StreamAssign
#print axioms CST2.StreamAssign.empty
#print axioms CST2.StreamAssign.live
#print axioms CST2.StreamAssign.now
#print axioms CST2.StreamAssign.unseen
#print axioms CST2.StreamAssign.separate
#print axioms CST2.StreamAssign.advance
#print axioms CST2.StreamAssign.private_step
#print axioms CST2.StreamAssign.law
#print axioms CST2.StreamAssign.continue_at
#print axioms CST2.StreamAssign.branch
#print axioms CST2.StreamAssign.node
