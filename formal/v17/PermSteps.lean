import PermLog
import FramedKey

/-! Incremental transcript. The graph contains first assignments only.
Every step either adds one entry in the specified support or reuses one
in either orientation. No offline change to a registered path is allowed. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.PermSteps
open PermLog

variable {R D : Type} [Zero R] [Zero D] [Fintype D]
variable (mix : R → R ≃ R)

inductive Step (G : Log R D) (x y : R × D) : Log R D → Prop
  | forward (hx : x ∉ G.image Prod.fst) (hy : y ∉ G.image Prod.snd)
      (live : Reach mix G x.2) (outside : y.2 ∉ F mix G) :
      Step G x y (insert (x,y) G)
  | remote (hx : x ∉ G.image Prod.fst) (hy : y ∉ G.image Prod.snd)
      (dead : ¬ Reach mix G x.2) :
      Step G x y (insert (x,y) G)
  | inverse (hx : x ∉ G.image Prod.fst) (hy : y ∉ G.image Prod.snd)
      (outside : x.2 ∉ F mix G) :
      Step G x y (insert (x,y) G)
  | repeatQuery (old : (x,y) ∈ G) : Step G x y G

variable {G H J : Log R D} {x y : R × D}

theorem advance (hg : Good mix G) (step : Step mix G x y H) : Good mix H := by
  cases step with
  | forward hx hy _ ho => exact good_insert mix hg hx hy (fun _ => ho)
  | remote hx hy hd => exact good_insert mix hg hx hy (fun h => (hd h).elim)
  | inverse hx hy ho =>
    exact good_insert mix hg hx hy (fun h => (ho ((memF ..).mpr (.inl h))).elim)
  | repeatQuery _ => exact hg

theorem includes (step : Step mix G x y H) : G ⊆ H ∧ (x,y) ∈ H := by
  cases step with
  | repeatQuery old => exact ⟨Subset.rfl,old⟩
  | _ => exact ⟨subset_insert ..,mem_insert_self ..⟩

theorem repeated (hg : Good mix G) (step : Step mix G x y H) {a b}
    (old : (a,b) ∈ G) (used : a=x ∨ b=y) : H = G ∧ a=x ∧ b=y := by
  have hh := advance mix hg step
  obtain ⟨sub,query⟩ := includes mix step
  have e : (a,b) = (x,y) := by
    rcases used with e|e
    · exact hh.inputs (sub old) query e
    · exact hh.outputs (sub old) query e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  refine ⟨?_,rfl,rfl⟩
  cases step <;> simp [old]

theorem forbidden_mono (sub : G ⊆ H) : F mix G ⊆ F mix H := by
  intro d hd
  apply (memF ..).mpr
  rcases (memF ..).mp hd with ⟨a,p,t⟩|⟨e,he,eq⟩
  · exact .inl ⟨a,p,mono mix sub t⟩
  · exact .inr ⟨e,sub he,eq⟩

/-- Existing forbidden capacities can gain no new trace. -/
theorem no_attach (step : Step mix G x y H)
    {z : R × D} {p} (hd : z.2 ∈ F mix G) (new : Trace mix H z p) :
    Trace mix G z p := by
  have aux (safe : Reach mix G x.2 → y.2 ∉ F mix G)
      (ht : Trace mix (insert (x,y) G) z p) : Trace mix G z p := by
    rcases split_path mix safe ht with t|⟨rfl,h,_⟩
    · exact t
    · exact (h hd).elim
  cases step with
  | forward _ _ _ ho => exact aux (fun _ => ho) new
  | remote _ _ hn => exact aux (fun h => (hn h).elim) new
  | inverse _ _ ho => exact aux (fun h => (ho ((memF ..).mpr (.inl h))).elim) new
  | repeatQuery _ => exact new

/-- A chronological extension, with repeats. -/
inductive Later : Log R D → Log R D → Prop
  | refl (G : Log R D) : Later G G
  | thenStep {G H J : Log R D} {x y : R × D} (past : Later G H) (step : Step mix H x y J) : Later G J

theorem maintained (past : Later mix G H) (hg : Good mix G) : Good mix H := by
  induction past with
  | refl => exact hg
  | thenStep _ st ih => exact advance mix ih st

theorem sublog (past : Later mix G H) : G ⊆ H := by
  induction past with
  | refl => exact Subset.rfl
  | thenStep _ st ih => exact ih.trans (includes mix st).1

theorem old_trace (past : Later mix G H) {z : R × D} {p} (hd : z.2 ∈ F mix G)
    (tr : Trace mix H z p) : Trace mix G z p := by
  induction past with
  | refl => exact tr
  | thenStep past step ih =>
    exact ih (no_attach mix step (forbidden_mono mix (sublog mix past) hd) tr)

/-- Once a queried input is unreachable it can never acquire a path.
This applies also to freshly sampled inputs of inverse queries. -/
theorem stays_dead (step : Step mix G x y H) (past : Later mix H J)
    (dead : ¬ Reach mix G x.2) : ¬ Reach mix J x.2 := by
  rintro ⟨a,p,t⟩
  have known : x.2 ∈ F mix H := (memF ..).mpr (.inr ⟨_,(includes mix step).2,rfl⟩)
  have th : Trace mix H (a,x.2) p := old_trace mix past (z := (a,x.2)) known t
  have aux (h : Trace mix (insert (x,y) G) (a,x.2) p) : False := by
    rcases split_path mix (x := x) (y := y) (fun r => (dead r).elim) h with
      u|⟨_,_,b,_,q,prev,_,_⟩
    · exact dead ⟨a,p,u⟩
    · exact dead ⟨b,q,prev⟩
  cases step with
  | repeatQuery _ => exact dead ⟨a,p,th⟩
  | _ => exact aux th

theorem same_end (hg : Good mix G) {z w p}
    (t : Trace mix G z p) (u : Trace mix G w p) : z = w := by
  induction t generalizing w with
  | start => cases u; rfl
  | @step a d b z q prev edge ih =>
    cases u with
    | step prev' edge' =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ih prev')
      exact congrArg Prod.snd (hg.inputs edge edge' rfl)

/-- A fresh reachable edge appends a genuinely new path. -/
theorem fresh (hg : Good mix G) (step : Step mix G x y H)
    (hx : x ∉ G.image Prod.fst) (live : Reach mix G x.2) :
    ∃ p, Last mix G x p ∧ Trace mix H y p ∧ ¬∃ z, Trace mix G z p := by
  have outside : y.2 ∉ F mix G := by
    cases step with
    | forward _ _ _ ho => exact ho
    | remote _ _ hn => exact (hn live).elim
    | inverse _ _ ho => exact (ho ((memF ..).mpr (.inl live))).elim
    | repeatQuery old => exact (hx (mem_image.mpr ⟨(x,y),old,rfl⟩)).elim
  obtain ⟨a,q,t⟩ := live
  let b := (mix a).symm x.1
  have hb : mix a b = x.1 := (mix a).apply_symm_apply _
  obtain ⟨sub,he⟩ := includes mix step
  have now : Trace mix H y (b::q) := by
    apply Trace.step (mono mix sub t)
    rw [hb]
    exact he
  refine ⟨b::q,⟨a,b,q,t,hb,rfl⟩,now,?_⟩
  rintro ⟨z,tz⟩
  have eq := same_end mix (advance mix hg step) now (mono mix sub tz)
  exact outside (eq ▸ reachable mix G tz)

variable {K : Type} (padded : K → List R)

/-- List of blocks, reversed. The first rate block has index zero. -/
def PathOf (k : K) (j : ℕ) := List.replicate j (0 : R) ++ padded k

omit [Fintype D] in
theorem previous {k : K} {i j : ℕ} (h : i ≤ j)
    (t : ∃ z, Trace mix G z (PathOf padded k j)) :
    ∃ z, Trace mix G z (PathOf padded k i) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction n with
  | zero => exact t
  | succ n ih =>
    obtain ⟨z,t⟩ := t
    simp only [PathOf,Nat.add_succ,List.replicate_succ,List.cons_append] at t
    cases t with
    | step prev _ => exact ih ⟨_,prev⟩

omit [Fintype D] in
theorem last_output {z p} (t : Trace mix G z p) (hp : p ≠ []) :
    ∃ e ∈ G, e.2 = z := by
  cases t with
  | start => exact (hp rfl).elim
  | step _ edge => exact ⟨_,edge,rfl⟩

/-- Count assigned keys, allowing the observed squeeze index to differ
for every key. Each requires a distinct logged first-block entry. -/
theorem stream_count (hg : Good mix G)
    (head : ∀ k, ∃ a xs, a ≠ 0 ∧ padded k = a :: xs)
    (inj : Function.Injective padded) (keys : Finset K)
    (seen : ∀ k ∈ keys, ∃ j z, Trace mix G z (PathOf padded k j)) :
    keys.card ≤ G.card := by
  have used : ∀ k : keys, ∃ e : G, Trace mix G e.val.2 (padded k.val) := by
    intro k
    obtain ⟨j,hj⟩ := seen k.val k.property
    obtain ⟨z,hz⟩ := previous mix padded (Nat.zero_le j) hj
    have tr : Trace mix G z (padded k.val) := hz
    obtain ⟨a,xs,_,ha⟩ := head k.val
    obtain ⟨e,he,rfl⟩ := last_output mix tr (by simp [ha])
    exact ⟨⟨e,he⟩,tr⟩
  choose f hf using used
  have hi : Function.Injective f := by
    intro k l h
    have tr := hf k
    rw [h] at tr
    exact Subtype.ext (inj (hg.unique tr (hf l) rfl).2)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hi

/-- The pair (stream, block number) attached to a reachable path is
unique, so a repeated call cannot allocate a different stream block. -/
theorem same_block (hg : Good mix G)
    (head : ∀ k, ∃ a xs, a ≠ 0 ∧ padded k = a :: xs)
    (inj : Function.Injective padded)
    {k l : K} {i j : ℕ} {z w : R × D} (cap : z.2 = w.2)
    (t : Trace mix G z (PathOf padded k i)) (u : Trace mix G w (PathOf padded l j)) :
    k = l ∧ i = j := by
  have eq := hg.unique t u cap
  have he : (k,i) = (l,j) := FramedKey.squeeze_inj padded head inj eq.2
  exact Prod.mk.inj he

end CST2.PermSteps
#print axioms CST2.PermSteps.advance
#print axioms CST2.PermSteps.includes
#print axioms CST2.PermSteps.repeated
#print axioms CST2.PermSteps.forbidden_mono
#print axioms CST2.PermSteps.no_attach
#print axioms CST2.PermSteps.maintained
#print axioms CST2.PermSteps.sublog
#print axioms CST2.PermSteps.old_trace
#print axioms CST2.PermSteps.stays_dead
#print axioms CST2.PermSteps.same_end
#print axioms CST2.PermSteps.fresh
#print axioms CST2.PermSteps.previous
#print axioms CST2.PermSteps.last_output
#print axioms CST2.PermSteps.stream_count
#print axioms CST2.PermSteps.same_block
