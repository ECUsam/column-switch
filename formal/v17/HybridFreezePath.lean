import HybridFreeze

/-! Deterministic extraction from a parsed CST3 log, with no assumed
chronology of the supplied authentication path. Lookup considers only
matching rows strictly before the specified cut. The recursive decoder
follows raw chaining states through every continuation of a leaf.
Positions use a reverse address and a forward route from the top node.
A canonical decoder can reject any invalid payload by returning none. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.HybridFreezePath
open TreeFreeze HybridFreeze
set_option maxHeartbeats 800000

variable {S B D V : Type} {m : ℕ}

def lookup (L : Log S B D m) (cut : ℕ) (r : Frame S) (d : D) : Option (D × B) :=
  let c := univ.filter fun i : Fin m =>
    i.val < cut ∧ L.frame i = r ∧ output L i = d
  if h : c.Nonempty then some (L.raw (c.min' h)) else none

variable {L : Log S B D m} {cut : ℕ}

theorem lookup_eq (ok : Clean L) {i : Fin m} {r : Frame S} {d : D}
    (earlier : i.val < cut) (role : L.frame i = r) (out : output L i = d)
    (used : link r ∨ finalRow r) :
    lookup L cut r d = some (L.raw i) := by
  let c := univ.filter fun j : Fin m =>
    j.val < cut ∧ L.frame j = r ∧ output L j = d
  have hi : i ∈ c := mem_filter.mpr ⟨mem_univ _,earlier,role,out⟩
  have hc : c.Nonempty := ⟨i,hi⟩
  have hj := (mem_filter.mp (min'_mem c hc)).2
  have he : c.min' hc = i := by
    rcases used with lk|f
    · exact unique_link ok (hj.2.1.symm ▸ lk) (role.symm ▸ lk) (hj.2.2.trans out.symm)
    · exact unique_final ok (hj.2.1.symm ▸ f) (hj.2.1.trans role.symm) (hj.2.2.trans out.symm)
  unfold lookup
  dsimp only
  rw [dite_eq_left hc,he]

/-- Number of predecessor links before the final raw block of a leaf.
The three CST3 choices have 3, 2 and 2 predecessor links respectively. -/
def extraBlocks : Fin 3 → ℕ := fun s => if s.val = 0 then 3 else 2

/-- No time constraint is imposed on the verifier's supplied chain.
Blocks here are stored in reverse order for recursion from the digest. -/
def Chain (L : Log S B D m) : ℕ → Fin m → List B → Prop
  | 0, i, bs => bs = [(L.raw i).2]
  | k+1, i, bs => ∃ j prev, L.frame j = .link ∧ output L j = (L.raw i).1 ∧
      Chain L k j prev ∧ bs = (L.raw i).2 :: prev

def readChain (L : Log S B D m) (cut : ℕ) : ℕ → D × B → Option (List B)
  | 0, z => some [z.2]
  | k+1, z => (lookup L cut .link z.1).bind fun w =>
      (readChain L cut k w).map (List.cons z.2)

theorem trace_chain (parse : Parsed L) (ok : Clean L) {k : ℕ} {i : Fin m}
    {bs : List B} (p : Chain L k i bs) (live : L.frame i ≠ .unused)
    (early : i.val < cut) : readChain L cut k (L.raw i) = some bs := by
  induction k generalizing i bs with
  | zero =>
    rw [Chain] at p
    rw [readChain,p]
  | succ k ih =>
    rw [Chain] at p
    obtain ⟨j,z,f,o,prev,rfl⟩ := p
    have h : j < i := link_before parse ok (by rw [f]; rfl) o live
    have t : j.val < cut := lt_trans (show j.val < i.val from h) early
    rw [readChain,lookup_eq ok t f o (.inl rfl),Option.bind_some]
    rw [ih prev (by simp [f]) t]
    rfl

/-- The verifier can provide rows in any order, with unexpanded
siblings. The two child slots of an internal node are ordered. -/
def Path (L : Log S B D m) (k : ℕ) (a : Address S) (d : D) :
    List Bool → List B → Prop
  | [], bs => ∃ i, L.frame i = .leaf a ∧ output L i = d ∧ Chain L k i bs
  | x :: xs, bs => ∃ i, L.frame i = .node a ∧ output L i = d ∧
      Path L k (child a x) (L.slot (L.raw i).2 x) xs bs

def readPath (L : Log S B D m) (cut k : ℕ) (a : Address S) (d : D) :
    List Bool → Option (List B)
  | [] => (lookup L cut (.leaf a) d).bind (readChain L cut k)
  | x :: xs => (lookup L cut (.node a) d).bind fun w =>
      readPath L cut k (child a x) (L.slot w.2 x) xs

theorem trace_path (parse : Parsed L) (ok : Clean L) {k : ℕ}
    {a : Address S} {d : D} {route : List Bool} {bs : List B}
    {j : Fin m} (slot : parent L j a = some d) (early : j.val < cut)
    (p : Path L k a d route bs) : readPath L cut k a d route = some bs := by
  induction route generalizing a d j with
  | nil =>
    rw [Path] at p
    obtain ⟨i,f,o,ch⟩ := p
    have h : i < j := slot_before ok slot (by rw [f]; rfl) o
    have t := lt_trans (show i.val < j.val from h) early
    rw [readPath,lookup_eq ok t f o (.inr rfl),Option.bind_some]
    exact trace_chain parse ok ch (by simp [f]) t
  | cons x xs ih =>
    rw [Path] at p
    obtain ⟨i,f,o,rest⟩ := p
    have h : i < j := slot_before ok slot (by rw [f]; rfl) o
    have t := lt_trans (show i.val < j.val from h) early
    rw [readPath,lookup_eq ok t f o (.inr rfl),Option.bind_some]
    exact ih (parent_node L f x) t rest

/-- The top slot is in the first wrapper block. Its final block is
looked up by the registered digest. The caller fixes the payload length
per specification. -/
def Auth (L : Log S B D m) (blocks : S → ℕ) (s : S) (root : D)
    (route : List Bool) (payload : List B) : Prop :=
  ∃ i j, L.frame i = .wrap s ∧ output L i = root ∧ L.frame j = .first s ∧
    output L j = (L.raw i).1 ∧
    Path L (blocks s) (s,[]) (L.top (L.raw j).2) route payload.reverse

def frozen (L : Log S B D m) (blocks : S → ℕ) (s : S)
    (root : D) (route : List Bool) : Option (List B) :=
  let cut := L.birth s root
  (lookup L cut (.wrap s) root).bind fun z =>
    (lookup L cut (.first s) z.1).bind fun w =>
      (readPath L cut (blocks s) (s,[]) (L.top w.2) route).map List.reverse

theorem freeze (parse : Parsed L) (ok : Clean L) {blocks : S → ℕ}
    {s : S} {root : D} {route : List Bool} {bs : List B}
    (a : Auth L blocks s root route bs) :
    frozen L blocks s root route = some bs := by
  obtain ⟨i,j,f,o,g,u,p⟩ := a
  have it : i.val < L.birth s root := by
    rw [← o]
    exact lt_of_not_ge (ok.reg i s f)
  have lt : j < i := link_before parse ok (by rw [g]; rfl) u (by simp [f])
  have jt := lt_trans (show j.val < i.val from lt) it
  have slot : parent L j (s,[]) = some (L.top (L.raw j).2) := by
    simp [parent,g]
  simp only [frozen,lookup_eq ok it f o (.inr rfl),Option.bind_some,
    lookup_eq ok jt g u (.inl rfl),trace_path parse ok slot jt p,
    Option.map_some,List.reverse_reverse]

theorem unique_payload (parse : Parsed L) (ok : Clean L) {blocks : S → ℕ}
    {s : S} {root : D} {route : List Bool} {x y : List B}
    (a : Auth L blocks s root route x) (b : Auth L blocks s root route y) : x = y :=
  Option.some.inj ((freeze parse ok a).symm.trans (freeze parse ok b))

/-- The same registered table answers all paths in an arbitrary
multiproof, including duplicate positions and independently verified
openings. The registered table is independent of the choice of paths. -/
theorem multi {I : Type} (parse : Parsed L) (ok : Clean L)
    (blocks : S → ℕ) (s : S) (root : D) (decode : List Bool → List B → Option V)
    (routes : I → List Bool) (payload : I → List B) (values : I → V)
    (auth : ∀ i, Auth L blocks s root (routes i) (payload i))
    (canon : ∀ i, decode (routes i) (payload i) = some (values i)) :
    ∀ i, (frozen L blocks s root (routes i)).bind (decode (routes i)) = some (values i) := by
  intro i
  rw [freeze parse ok (auth i)]
  exact canon i

end CST2.HybridFreezePath
