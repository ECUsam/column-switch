import MerkleLinks

/-! A registration freezes every later authenticated path in the parsed
log, even for a proof which leaves sibling subtrees unexpanded. The
witness includes the full leaf payload, not merely its hash. -/

open Finset
open scoped Classical
noncomputable section
namespace RationalSwitch.Merkle
open Journal Joint Compose
variable {I H R : Type} {A : I → Type} [DecidableEq I]
variable {spec : Layout A} {p : Program A H R}

def Sealed (c : Bool) (a : Addr) (d : Digest) (e : Entry) : Prop :=
  e.op.final c = some a ∧ e.output = d ∧ (a = wrapAt c a.tail → e.op.isWrapper)

/-- One path may share arbitrary initial segments with other openings. -/
inductive Reach (c t : Bool) (root : Digest) (s : Finset I) (f : I → Entry) : Addr → Digest → Prop
  | first : Reach c t root s f (wrapAt c t) root
  | child {a : Addr} {d : Digest} {i : I} {v : Block}
      (height : a.h ≤ depth c a.tail)
      (parent : Reach c t root s f a.parent d)
      (mem : i ∈ s) (bound : Sealed c a.parent d (f i))
      (slot : (f i).op.children = some v) :
      Reach c t root s f a (pick a v)

def Opened (c t : Bool) (root : Digest) (s : Finset I) (f : I → Entry)
    (pos : ℕ) (data : List Block) :=
  ∃ i ∈ s, Reach c t root s f ⟨t,0,pos⟩ (f i).output ∧
    (f i).op = .leaf ⟨t,0,pos⟩ data

namespace Machine
variable (m : Machine spec p)

def registered (w : Tape A) (u : I) (b : Bool) (root : Digest) :=
  u ∈ calls p w ∧ ((spec.code u).isKey ∨ spec.code u = .external) ∧ m.roots u b = some root

theorem prior_reg {w : Tape A} {u i : I} {b : Bool} {root : Digest}
    (reg : m.registered w u b root) (ep : u ∈ earlier (calls p w) i) :
    root ∈ (m.snapshotAt w i).registered b := by
  unfold snapshotAt snapshot
  dsimp only [addresses]
  rw [prefix_keys]
  exact mem_image.mpr ⟨u,mem_filter.mpr
    ⟨mem_filter.mpr ⟨List.mem_toFinset.mpr ep,reg.2.1⟩,by simp [reg.2.2]⟩,by simp [reg.2.2]⟩

theorem earlier_root {w : Tape A} {u i : I} {t : Bool} {d : Digest}
    (ns : ∀ j, ¬ m.stop w j) (reg : m.registered w u t d)
    (hi : i ∈ (Journal.log spec p w).raw)
    (boundHit : Sealed m.compact (wrapAt m.compact t) d (m.entry w i)) :
    i ∈ (m.snapshotAt w u).past := by
  obtain ⟨hi',hr⟩ := mem_filter.mp hi
  have hm : i ∈ calls p w := List.mem_toFinset.mp hi'
  have ne : u ≠ i := by
    rintro rfl
    have hc := reg.2.1
    cases h : spec.code u <;> simp [h,Code.isRaw,Code.isKey] at hc hr
  apply m.prefix_past w _ hr
  apply Journal.order hm ne
  intro ep
  apply m.safe w ns hm hr
  exact Or.inr (Or.inr ⟨_,boundHit.1,Or.inr ⟨boundHit.2.2 rfl,boundHit.2.1.symm ▸ m.prior_reg reg ep⟩⟩)

theorem earlier_child {w : Tape A} {j k : I} {a : Addr} {v : Block}
    (ns : ∀ i, ¬ m.stop w i) (hr : (spec.code j).isRaw)
    (hs : (m.entry w j).op.slot m.compact = some (a.parent,v))
    (hk : k ∈ (Journal.log spec p w).raw)
    (boundHit : Sealed m.compact a (pick a v) (m.entry w k)) : k ∈ earlier (calls p w) j := by
  have ne : j ≠ k := by
    rintro rfl
    exact exclusive boundHit.1 hs
  obtain ⟨hk',raw⟩ := mem_filter.mp hk
  have hm : k ∈ calls p w := List.mem_toFinset.mp hk'
  apply Journal.order hm ne
  intro ep
  apply m.safe w ns hm raw
  refine Or.inr (Or.inr ⟨_,boundHit.1,Or.inl ⟨j,m.prefix_past w ep hr,?_⟩⟩)
  rw [m.prefix_entry w ep hr]
  exact Or.inr ⟨v,hs,boundHit.2.1.symm⟩

theorem path_frozen {w : Tape A} {u : I} {t : Bool} {d g : Digest} {a : Addr}
    (ns : ∀ i, ¬ m.stop w i) (reg : m.registered w u t d)
    (path : Reach m.compact t d (Journal.log spec p w).raw (m.entry w) a g) :
    Reach m.compact t d (m.snapshotAt w u).past (m.snapshotAt w u).record a g ∧
      ∀ i ∈ (Journal.log spec p w).raw, Sealed m.compact a g (m.entry w i) →
        i ∈ (m.snapshotAt w u).past := by
  induction path with
  | first => exact ⟨.first,fun _ hi h => m.earlier_root ns reg hi h⟩
  | @child a g i v height parent mem bound slot ih =>
    have hpre := ih.2 i mem bound
    have hg := hpre
    unfold snapshotAt snapshot at hg
    dsimp only [addresses] at hg
    rw [prefix_keys] at hg
    obtain ⟨ha,hb⟩ := mem_filter.mp hg
    have hei : i ∈ earlier (calls p w) u := List.mem_toFinset.mp ha
    have eq := m.prefix_entry w hei hb
    refine ⟨.child height ih.1 hpre (by rw [eq];exact bound) (by rw [eq];exact slot),?_⟩
    intro k hk boundHit
    obtain ⟨j,prev,hj,hslot⟩ := m.slot_prior w (first_seen hei) hb bound.1 slot
    have hu : j ∈ earlier (calls p w) u := by
      rcases prev with eq | ep
      · exact eq.symm ▸ hei
      · exact (first_iff _ _ _).mpr (lt_trans ((first_iff _ _ _).mp ep)
          ((first_iff _ _ _).mp hei))
    have before' := m.earlier_child ns hj hslot hk boundHit
    apply m.prefix_past w _ (mem_filter.mp hk).2
    exact (first_iff _ _ _).mpr (lt_trans ((first_iff _ _ _).mp before')
      ((first_iff _ _ _).mp hu))

theorem opening_frozen {w : Tape A} {u : I} {t : Bool} {root : Digest}
    {pos : ℕ} {data : List Block}
    (ns : ∀ i, ¬ m.stop w i) (reg : m.registered w u t root)
    (opened : Opened m.compact t root (Journal.log spec p w).raw (m.entry w) pos data) :
    Opened m.compact t root (m.snapshotAt w u).past (m.snapshotAt w u).record pos data := by
  obtain ⟨i,mem,path,leaf⟩ := opened
  obtain ⟨path',cover⟩ := m.path_frozen ns reg path
  have hp : i ∈ (m.snapshotAt w u).past := by
    refine cover i mem ⟨by rw [leaf];rfl,rfl,?_⟩
    intro h
    have e : (0 : ℕ) = depth m.compact t + 1 := congrArg Addr.h h
    exact False.elim (Nat.succ_ne_zero _ e.symm)
  refine ⟨i,hp,?_⟩
  have he := hp
  unfold snapshotAt snapshot at he
  dsimp only [addresses] at he
  rw [prefix_keys] at he
  obtain ⟨ha,hb⟩ := mem_filter.mp he
  rw [m.prefix_entry w (List.mem_toFinset.mp ha) hb]
  exact ⟨path',leaf⟩

end Machine
end RationalSwitch.Merkle
