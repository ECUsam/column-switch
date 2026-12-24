import PrefixEntropy

/-! An oriented permutation query and its exact cell of completions.
The graph is stored newest first and always in forward order. -/
open Finset
open scoped Classical
noncomputable section
namespace RationalSwitch.Prefix
open Joint

abbrev Graph := List (Point × Point)
abbrev World := Equiv.Perm Point

def orient (d : Bool) (π : World) : World := if d then π.symm else π

def oriented (d : Bool) : Equiv.Perm World where
  toFun := orient d
  invFun := orient d
  left_inv π := by cases d <;> rfl
  right_inv π := by cases d <;> rfl

theorem flipBack (d : Bool) (p : Point × Point) : direction d (direction d p) = p := by
  cases d <;> rfl

theorem flipped (d : Bool) (p : Point × Point) (π : World) :
    orient d π (direction d p).1 = (direction d p).2 ↔ π p.1 = p.2 := by
  cases d
  · exact Iff.rfl
  · change π.symm p.2 = p.1 ↔ π p.1 = p.2
    rw [Equiv.symm_apply_eq]
    exact eq_comm

def edges (g : Graph) (d : Bool) := g.toFinset.image (direction d)

theorem free (g : Graph) (d : Bool) (x : Point) :
    freeQuery (edges g d) x ↔ ∀ p ∈ g, (direction d p).1 ≠ x := by
  simp only [freeQuery, edges, mem_image, List.mem_toFinset]
  constructor
  · exact fun no p hp eq => no ⟨_, ⟨p,hp,rfl⟩,eq⟩
  · rintro h ⟨_,⟨p,hp,rfl⟩,eq⟩
    exact h p hp eq

theorem fresh_cons {g : Graph} (once : g.Nodup) {d : Bool} {x : Point}
    (fresh : freeQuery (edges g d) x) (y : Point) :
    (direction d (x,y) :: g).Nodup := by
  apply List.nodup_cons.mpr
  exact ⟨fun hm => (free _ _ _).mp fresh _ hm (congrArg Prod.fst (flipBack d _)),once⟩

theorem remembered {g : Graph} {d : Bool} {x : Point}
    (seen : ¬ freeQuery (edges g d) x) :
    ∃ p ∈ g, (direction d p).1 = x := by
  rw [free] at seen
  push Not at seen
  exact seen

def cached {g : Graph} {d : Bool} {x : Point}
    (seen : ¬ freeQuery (edges g d) x) : Point :=
  (direction d (Classical.choose (remembered seen))).2

variable {Ω Z : Type}

def Fixed (view : Ω ≃ World × Z) (z : Z) (g : Graph) (l : Finset Ω) : Prop :=
  ∀ x, x ∈ l ↔ (view x).2 = z ∧ ∀ p ∈ g, (view x).1 p.1 = p.2

theorem Fixed.cached_eq {view : Ω ≃ World × Z} {z : Z} {g : Graph} {l : Finset Ω}
    (h : Fixed view z g l) {d : Bool} {x : Point} (seen : ¬ freeQuery (edges g d) x)
    {a : Ω} (ha : a ∈ l) : orient d (view a).1 x = cached seen := by
  obtain ⟨hp,eq⟩ := Classical.choose_spec (remembered seen)
  have p := (flipped d _ _).mpr (((h a).mp ha).2 _ hp)
  rw [eq] at p
  exact p

def expose (view : Ω ≃ World × Z) (z : Z) (g : Graph) (d : Bool) (x : Point)
    (fresh : freeQuery (edges g d) x) : Exposure Ω Rate Cap where
  Z := Z
  view := view.trans (Equiv.prodCongr (oriented d) (Equiv.refl _))
  other := {z}
  edges := edges g d
  query := x
  fresh := fresh
  rates := by rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  caps := by rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]

theorem Fixed.pinned {view : Ω ≃ World × Z} {z : Z} {g : Graph} {l : Finset Ω}
    (h : Fixed view z g l) {d : Bool} {x : Point} (fresh : freeQuery (edges g d) x) :
    (expose view z g d x fresh).Pinned l := by
  intro a
  rw [h a]
  apply and_congr_right
  intro _
  constructor
  · rintro fits p hp
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
    exact (flipped d _ _).mpr (fits u (List.mem_toFinset.mp hu))
  · intro pins p hp
    exact (flipped d _ _).mp (pins _ (mem_image.mpr ⟨p,List.mem_toFinset.mpr hp,rfl⟩))

theorem Fixed.more {view : Ω ≃ World × Z} {z : Z} {g : Graph} {l : Finset Ω}
    (h : Fixed view z g l) {d : Bool} {x : Point} (fresh : freeQuery (edges g d) x)
    (y : Point) :
    Fixed view z (direction d (x,y) :: g) (fibre l (expose view z g d x fresh).answer y) := by
  intro a
  rw [fibre_member,h a]
  have eq := flipped d (direction d (x,y)) (view a).1
  rw [flipBack] at eq
  simp only [List.forall_mem_cons]
  change ((_ ∧ _) ∧ orient d (view a).1 x = y) ↔ _
  rw [show orient d (view a).1 x = y ↔ _ from eq]
  exact and_assoc.trans (and_congr_right fun _ => and_comm)

def blocked (g : Graph) := (Frontier.scan (0:Cap) g).blocked
def available (g : Graph) (d : Bool) := remaining (edges g d)

theorem unused {D : Type} [Fintype D] {G : Finset (D × D)} {y : D}
    (h : ∀ e ∈ G, e.2 ≠ y) : y ∈ remaining G := by
  rw [remaining, mem_sdiff]
  exact ⟨mem_univ _, fun he => by obtain ⟨p,hp,eq⟩ := mem_image.mp he; exact h p hp eq⟩

theorem row_mem {R K : Type} [Fintype K] {r : R} {c : K}
    {u : Finset (R × K)} {b : Finset K} : c ∈ row u b r ↔ (r,c) ∈ u ∧ c ∉ b := by
  simp only [row, mem_filter, mem_univ, true_and]

theorem rowFull {R K : Type} [Fintype R] [Fintype K] (G : Finset ((R × K) × (R × K)))
    (b : Finset K) (small : b.card + G.card < Fintype.card K) (r : R) :
    (row (remaining G) b r).Nonempty := by
  let denied := G.image (fun p => p.2.2)
  have hu : (b ∪ denied).card < (univ : Finset K).card := by
    rw [card_univ]
    exact lt_of_le_of_lt ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) small
  obtain ⟨c,hc⟩ := exists_mem_notMem_of_card_lt_card hu
  have outside := not_or.mp (mt mem_union.mpr hc.2)
  refine ⟨c,row_mem.mpr ⟨unused ?_,outside.1⟩⟩
  intro p hp he
  exact outside.2 (mem_image.mpr ⟨p,hp,congrArg Prod.snd he⟩)

theorem row_used {R K : Type} [Fintype K] (u : Finset (R × K)) (b : Finset K) (r : R)
    (h : (row u b r).Nonempty) : u.Nonempty := by
  obtain ⟨c,hc⟩ := h
  exact ⟨(r,c),(row_mem.mp hc).1⟩

theorem filled {g : Graph} (small : g.length < 2^128) (d : Bool) (r : Rate) :
    (row (available g d) (blocked g) r).Nonempty := by
  have hd : (edges g d).card ≤ g.length := card_image_le.trans (List.toFinset_card_le g)
  have hb : (blocked g).card ≤ g.length+1 := (Frontier.bounded (0:Cap) g).2
  have low : (blocked g).card + (edges g d).card < Fintype.card Cap := by
    rw [Fintype.card_fin]
    omega
  exact rowFull (edges g d) (blocked g) low r

theorem nonempty {g : Graph} (small : g.length < 2^128) (d : Bool) :
    (available g d).Nonempty :=
  row_used (available g d) (blocked g) default (filled small d default)

end RationalSwitch.Prefix
