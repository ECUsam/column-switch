import MerkleFreeze

/-! Each canonical registered path defines at most one leaf payload.
The extraction function performs a lookup on the pre-registration
snapshot, even if the accepted opening only arrives later. -/
open Finset
open scoped Classical
noncomputable section
namespace RationalSwitch.Merkle
open Journal Joint Compose

variable {I H R : Type} {A : I → Type}
variable {spec : Layout A} {p : Program A H R}

def UniqueFinal (c : Bool) (s : Finset I) (f : I → Entry) :=
  ∀ i ∈ s, ∀ j ∈ s, ∀ a, (f i).op.final c = some a → (f j).op.final c = some a →
    (f i).output = (f j).output → i = j

theorem Reach.unique {c t : Bool} {root g g' : Digest} {a : Addr} {s : Finset I} {f : I → Entry}
    (uniq : UniqueFinal c s f) (x : Reach c t root s f a g)
    (y : Reach c t root s f a g') : g = g' := by
  induction x generalizing g' with
  | first =>
    cases y with
    | first => rfl
    | child height => exact False.elim (Nat.not_succ_le_self _ height)
  | @child a d i v ht _ hi h hslot ih =>
    cases y with
    | first => exact False.elim (Nat.not_succ_le_self _ ht)
    | @child _ d' j v' _ path hj h' hslot' =>
      have eq : i = j := uniq i hi j hj _ h.1 h'.1
        (h.2.1.trans ((ih path).trans h'.2.1.symm))
      subst j
      exact congrArg (pick a) (Option.some.inj (hslot.symm.trans hslot'))

theorem Opened.unique {c t : Bool} {root : Digest} {s : Finset I} {f : I → Entry}
    {pos : ℕ} {xs ys : List Block} (uniq : UniqueFinal c s f)
    (x : Opened c t root s f pos xs) (y : Opened c t root s f pos ys) : xs = ys := by
  obtain ⟨i,hi,r,a⟩ := x
  obtain ⟨j,hj,r',b⟩ := y
  have eq := uniq i hi j hj ⟨t,0,pos⟩ (by rw [a];rfl) (by rw [b];rfl)
    (Reach.unique uniq r r')
  subst j
  exact (Op.leaf.inj (a.symm.trans b)).2

namespace Machine
variable [DecidableEq I] (m : Machine spec p)

theorem no_duplicate {w : Tape A} (ns : ∀ i, ¬ m.stop w i) {i j : I} {a : Addr}
    (e : i ∈ earlier (calls p w) j)
    (raw : (spec.code i).isRaw) (hj : j ∈ (Journal.log spec p w).raw)
    (fi : (m.entry w i).op.final m.compact = some a)
    (fj : (m.entry w j).op.final m.compact = some a)
    (out : (m.entry w i).output = (m.entry w j).output) : False := by
  obtain ⟨mem,hr⟩ := mem_filter.mp hj
  apply m.safe w ns (List.mem_toFinset.mp mem) hr
  refine Or.inr (Or.inr ⟨_,fj,Or.inl ⟨i,m.prefix_past w e raw,?_⟩⟩)
  rw [m.prefix_entry w e raw]
  exact Or.inl ⟨fi,out⟩

theorem distinct {w : Tape A} (ns : ∀ i, ¬ m.stop w i) :
    UniqueFinal m.compact (Journal.log spec p w).raw (m.entry w) := by
  intro i hi j hj a fi fj out
  by_contra ne
  by_cases e : i ∈ earlier (calls p w) j
  · exact m.no_duplicate ns e (mem_filter.mp hi).2 hj fi fj out
  · have hj' := List.mem_toFinset.mp (mem_filter.mp hj).1
    exact m.no_duplicate ns (Journal.order hj' ne e) (mem_filter.mp hj).2 hi fj fi out.symm

theorem snap_unique {w : Tape A} (ns : ∀ i, ¬ m.stop w i) (u : I) :
    UniqueFinal m.compact (m.snapshotAt w u).past (m.snapshotAt w u).record := by
  intro i hi j hj a fi fj out
  have prior (k : I) (hk : k ∈ (m.snapshotAt w u).past) :
      k ∈ (Journal.log spec p w).raw ∧ (m.snapshotAt w u).record k = m.entry w k := by
    unfold snapshotAt snapshot at hk
    dsimp only [addresses] at hk
    rw [prefix_keys] at hk
    obtain ⟨mem,hr⟩ := mem_filter.mp hk
    have e : k ∈ earlier (calls p w) u := List.mem_toFinset.mp mem
    exact ⟨mem_filter.mpr ⟨List.mem_toFinset.mpr (first_seen e),hr⟩,m.prefix_entry w e hr⟩
  obtain ⟨mi,ei⟩ := prior i hi
  obtain ⟨mj,ej⟩ := prior j hj
  rw [ei] at fi out
  rw [ej] at fj out
  exact m.distinct ns i mi j mj a fi fj out

def recover (w : Tape A) (u : I) (t : Bool) (d : Digest) (pos : ℕ) : Option (List Block) :=
  let s := m.snapshotAt w u
  if h : ∃ data, Opened m.compact t d s.past s.record pos data
  then some (Classical.choose h)
  else none

theorem recover_exact {w : Tape A} {u : I} {t : Bool} {root : Digest}
    {pos : ℕ} {data : List Block}
    (ns : ∀ i, ¬ m.stop w i) (reg : m.registered w u t root)
    (opened : Opened m.compact t root (Journal.log spec p w).raw (m.entry w) pos data) :
    m.recover w u t root pos = some data := by
  have old := m.opening_frozen ns reg opened
  have h := Exists.intro data old
  unfold recover
  dsimp only
  rw [dite_eq_left h]
  exact congrArg some (Opened.unique (m.snap_unique ns u) (Classical.choose_spec h) old)

/-- Later extensions of the interaction cannot affect the selected leaf.
Equality of the typed, observed prefix suffices, with no agreement on unseen
tape entries and no constraints on the subsequent openings. -/
theorem recover_prefix {w w' : Tape A} {u : I}
    (prefixEq : tracePrefix w (earlier (calls p w) u) =
      tracePrefix w' (earlier (calls p w') u)) (t : Bool) (d : Digest) (pos : ℕ) :
    m.recover w u t d pos = m.recover w' u t d pos := by
  unfold recover snapshotAt
  rw [prefixEq]

/-- A client decodes only canonical complete leaves. The same decoder
therefore succeeds on the frozen table even for a partial multiproof. -/
theorem canonical {Y : Type} (decode : List Block → Option Y) {y : Y}
    {w : Tape A} {u : I} {t : Bool} {root : Digest} {pos : ℕ} {data : List Block}
    (ns : ∀ i, ¬ m.stop w i) (reg : m.registered w u t root)
    (opened : Opened m.compact t root (Journal.log spec p w).raw (m.entry w) pos data)
    (hy : decode data = some y) :
    (m.recover w u t root pos).bind decode = some y := by
  rw [m.recover_exact ns reg opened]
  exact hy

end Machine
end RationalSwitch.Merkle
