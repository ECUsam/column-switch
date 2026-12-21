import ProductAverage
import Mathlib.Data.Fintype.Order

/-! Appendix B.4. A finite log of first assignments. The same graph is
queried in both directions. Paths are stored in reverse order. The ith
arrival rate determines a bijection from block values to queried rates. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.PermLog

abbrev Log (R D : Type) := Finset ((R × D) × (R × D))

variable {R D : Type} [Zero R] [Zero D] [Fintype D]
variable (mix : R → R ≃ R) (G : Log R D)

inductive Trace : R × D → List R → Prop
  | start : Trace (0,0) []
  | step {a : R} {d : D} {b : R} {z : R × D} {q : List R}
      (prev : Trace (a,d) q) (edge : ((mix a b,d),z) ∈ G) :
      Trace z (b :: q)

def Reach (d : D) : Prop := ∃ a p, Trace mix G (a,d) p

def F : Finset D :=
  univ.filter fun d => Reach mix G d ∨ ∃ e ∈ G, e.1.2 = d

def Last (x : R × D) (p : List R) : Prop :=
  ∃ (a b : R) (q : List R), Trace mix G (a,x.2) q ∧ mix a b = x.1 ∧ p = b :: q

structure Good : Prop where
  inputs : Set.InjOn Prod.fst (G : Set ((R × D) × (R × D)))
  outputs : Set.InjOn Prod.snd (G : Set ((R × D) × (R × D)))
  unique : ∀ {z w p q}, Trace mix G z p → Trace mix G w q → z.2 = w.2 → z = w ∧ p = q
  small : (F mix G).card ≤ G.card + 1

theorem memF (d : D) :
    d ∈ F mix G ↔ Reach mix G d ∨ ∃ e ∈ G, e.1.2 = d := by
  simp only [F,mem_filter,mem_univ,true_and]

theorem reachable {z : R × D} {p : List R} (h : Trace mix G z p) : z.2 ∈ F mix G :=
  (memF ..).mpr (.inl ⟨z.1,p,h⟩)

theorem nonempty : (F mix G).Nonempty :=
  ⟨0,reachable mix G (z := (0,0)) .start⟩

theorem initial : Good mix (∅ : Log R D) := by
  have empty : ∀ {z p}, Trace mix (∅ : Log R D) z p → z = (0,0) ∧ p = [] := by
    intro z p h
    cases h with
    | start => exact ⟨rfl,rfl⟩
    | step _ edge => simp at edge
  constructor
  · intro x hx
    simp at hx
  · intro x hx
    simp at hx
  · intro z w p q h k _
    exact ⟨(empty h).1.trans (empty k).1.symm,(empty h).2.trans (empty k).2.symm⟩
  · have sub : F mix (∅ : Log R D) ⊆ {0} := by
      intro d hd
      rcases (memF ..).mp hd with ⟨a,p,h⟩|⟨e,he,_⟩
      · exact mem_singleton.mpr (congrArg Prod.snd (empty h).1)
      · simp at he
    simpa only [card_empty,zero_add,card_singleton] using card_le_card sub

variable {G} {x y : R × D}

omit [Fintype D] in
theorem mono {H : Log R D} (sub : G ⊆ H) {z p} (t : Trace mix G z p) :
    Trace mix H z p := by
  induction t with
  | start => exact .start
  | step _ edge ih => exact .step ih (sub edge)

theorem last_unique (hg : Good mix G) {p q} (h : Last mix G x p) (k : Last mix G x q) :
    p = q := by
  obtain ⟨a,b,u,ta,ea,rfl⟩ := h
  obtain ⟨a',b',u',ta',ea',rfl⟩ := k
  obtain ⟨e,rfl⟩ := hg.unique ta ta' rfl
  have eq : a = a' := congrArg Prod.fst e
  subst a'
  rw [(mix a).injective (ea.trans ea'.symm)]

/-- The fresh edge can only be the last edge on a newly reachable path.
An unseen forward input or a new inverse input generates no such path. -/
theorem split_path (safe : Reach mix G x.2 → y.2 ∉ F mix G)
    {z p} (path : Trace mix (insert (x,y) G) z p) :
    Trace mix G z p ∨ z = y ∧ y.2 ∉ F mix G ∧ Last mix G x p := by
  induction path with
  | start => exact .inl .start
  | @step a d b z q _ edge ih =>
    rcases ih with h|⟨e,f,a',b',q',t,_,_⟩
    · rcases mem_insert.mp edge with eq|old
      · have hx : (mix a b,d) = x := congrArg Prod.fst eq
        have hy : z = y := congrArg Prod.snd eq
        subst x
        exact .inr ⟨hy,safe ⟨a,q,h⟩,a,b,q,h,rfl,rfl⟩
      · exact .inl (.step h old)
    · exfalso
      apply f
      have hd : d = y.2 := congrArg Prod.snd e
      rcases mem_insert.mp edge with eq|old
      · have he : d = x.2 := congrArg (fun z : (R × D) × (R × D) => z.1.2) eq
        rw [← hd,he]
        exact (memF ..).mpr (.inl ⟨a',q',t⟩)
      · exact (memF ..).mpr (.inr ⟨_,old,hd⟩)

/-- Inserting an edge consumes at most one further forbidden capacity. -/
theorem avoid_subset (safe : Reach mix G x.2 → y.2 ∉ F mix G) :
    F mix (insert (x,y) G) ⊆
      insert (if Reach mix G x.2 then y.2 else x.2) (F mix G) := by
  intro d hd
  rw [mem_insert]
  rcases (memF ..).mp hd with ⟨a,p,t⟩|⟨e,he,eq⟩
  · rcases split_path mix safe t with old|⟨h,_,a',_,p',t',_,_⟩
    · exact .inr (reachable mix G old)
    · left
      rw [ite_eq_left (show Reach mix G x.2 from ⟨a',p',t'⟩)]
      exact congrArg Prod.snd h
  · rcases mem_insert.mp he with rfl|he
    · by_cases live : Reach mix G x.2
      · exact .inr ((memF ..).mpr (.inl (eq ▸ live)))
      · left
        rw [ite_eq_right live]
        exact eq.symm
    · exact .inr ((memF ..).mpr (.inr ⟨e,he,eq⟩))

theorem left_card (hg : Good mix G) :
    (G.image Prod.fst).card = G.card :=
  card_image_iff.mpr hg.inputs

theorem right_card (hg : Good mix G) :
    (G.image Prod.snd).card = G.card :=
  card_image_iff.mpr hg.outputs

omit [Zero R] [Zero D] [Fintype D] in
theorem inj_insert {α β : Type} [DecidableEq α] [DecidableEq β] {f : α → β} {s : Finset α} {u : α}
    (hi : Set.InjOn f (s : Set α)) (hn : f u ∉ s.image f) :
    Set.InjOn f ((insert u s : Finset α) : Set α) := by
  intro a ha0 b hb0 e
  rcases mem_insert.mp ha0 with rfl|ha <;> rcases mem_insert.mp hb0 with rfl|hb
  · rfl
  · exact False.elim (hn (mem_image.mpr ⟨b,hb,e.symm⟩))
  · exact False.elim (hn (mem_image.mpr ⟨a,ha,e⟩))
  · exact hi ha hb e

theorem good_insert (hg : Good mix G)
    (hx : x ∉ G.image Prod.fst) (hy : y ∉ G.image Prod.snd)
    (safe : Reach mix G x.2 → y.2 ∉ F mix G) :
    Good mix (insert (x,y) G) := by
  refine ⟨inj_insert (u := (x,y)) hg.inputs hx,inj_insert (u := (x,y)) hg.outputs hy,?_,?_⟩
  · intro z w p q h k eq
    rcases split_path mix safe h with old|⟨rfl,f,a⟩ <;>
      rcases split_path mix safe k with old'|⟨hw,f',b⟩
    · exact hg.unique old old' eq
    · exfalso
      apply f'
      rw [← hw,← eq]
      exact reachable mix G old
    · exfalso
      apply f
      rw [eq]
      exact reachable mix G old'
    · exact ⟨hw.symm,last_unique mix hg a b⟩
  · have hn : (x,y) ∉ G := fun h => hx (mem_image.mpr ⟨(x,y),h,rfl⟩)
    rw [card_insert_of_notMem hn]
    exact (card_le_card (avoid_subset mix safe)).trans
      ((card_insert_le ..).trans (Nat.add_le_add_right hg.small 1))

end CST2.PermLog
#print axioms CST2.PermLog.memF
#print axioms CST2.PermLog.reachable
#print axioms CST2.PermLog.nonempty
#print axioms CST2.PermLog.initial
#print axioms CST2.PermLog.mono
#print axioms CST2.PermLog.last_unique
#print axioms CST2.PermLog.split_path
#print axioms CST2.PermLog.avoid_subset
#print axioms CST2.PermLog.left_card
#print axioms CST2.PermLog.right_card
#print axioms CST2.PermLog.inj_insert
#print axioms CST2.PermLog.good_insert
