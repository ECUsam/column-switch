import V17Turn
import V16Concrete

/-! A first-read table contains only typed protocol inputs and a split
of the answer alphabet. It never stores a predicate, a local fee, the
challenged coordinate or an accepted transcript. The Source condition
checks the origin of the inputs in the log; it is not a claim about an
implementation of that log. -/
open Finset Polynomial
open scoped Classical
noncomputable section
namespace CST2.V17Register
open FreshOrder V16Index DualRegister DualDocket V16Parse
open V16Theorem V16Hybrid V16RankComplete V16TailDigits
open HybridExperiment HybridOnline HybridTargetsFrame ProductAverage OnlineLoss
open Tensor HonestRun HonestEnd DualTurn V17Turn
set_option maxRecDepth 26000
set_option maxHeartbeats 5500000
set_option genSizeOf false
set_option genInjectivity false

inductive Request (F K : Type) [Field F] [Field K] [Algebra F K] [Fintype K] :
    Type → Type 1 where
  | pair {N : Type} (fin : Fintype N) (D : N → Word Bool 14 → F) (Y : N → Word Bool 5 → F) :
      Request F K (MotherAnchor.Pair K 5 14)
  | project {N : Type} (fin : Fintype N) (D : N → Word Bool 14 → F) (Y : N → Word Bool 5 → F)
      (z : MotherAnchor.Pair K 5 14) (q₀ : CST2.Bind.Claim F K 5 14)
      (q : Fin 4 → CST2.Bind.Claim F K 5 14) : Request F K (Head.Draw K (Fin 4) 5)
  | sample (a : ReverseBatch.State K (Vec K 8) 8192) (x : Vec K 8) :
      Request F K (Fin 32 → Fin 8192)
  | quadratic {k : ℕ} (x w : Vec K (k+1)) (g : K[X]) : Request F K K
  | turn {N n i k m Z : ℕ} {d : WorkNumbers.Stage}
      (z : Frozen K N n i k m Z d) (u : Fin 5) (x : V16Switch.TurnTape K N i) :
      Request F K (Answer K N i u)

variable {J P S : Type} [DecidableEq J] {Y : J → Type} [∀ j, Fintype (Y j)]
    {p : ℕ} {D : GatePath.Codec P Y}
    {Spec F K A : Type} [Field F] [Field K] [Fintype F] [Fintype K] [Algebra F K]

def evaluate : {A : Type} → Request F K A → A → Prop
  | _, .pair fin D Y, z => letI := fin; z ∈ DualHeadCount.anchors K D Y
  | _, .project fin D Y z q₀ q, x => letI := fin; x ∈ DualHeadCount.projected D Y z q₀ q
  | _, .sample a x, d => (DualEndRates.sample a x).test d
  | _, .quadratic x w g, y => (EndFees.quadratic x w g).test y
  | _, .turn z u v, y => inspect z u v y

structure Cell (F K B : Type) [Field F] [Field K] [Fintype K] [Algebra F K] where
  alphabet : Type
  n : ℕ
  pos : 0 < n
  split : B ≃ alphabet × Fin n
  request : Request F K alphabet

structure Table (D : GatePath.Codec P Y) (p : ℕ) (F K S : Type)
    [Field F] [Field K] [Fintype K] [Algebra F K] where
  prime : p = 2013265921 ∨ p = 2130706433
  rates : ∀ a, D.rate a ∈ HybridLocal.etas p .hybrid
  lookup : ∀ k, S → Others Y k → Option (Cell F K (Y k))

variable (M : Machine Y S) (s : S) (r : Table D p F K S)

/-- Only the state before the first read, and the other coordinates,
are visible to lookup. A missing entry cannot fire. -/
def index (t : ℕ) : Index D p where
  prime := r.prime
  rates := r.rates
  test k o y := ∃ (v : ∀ j, Y j) (state : S) (cell : Cell F K (Y k)),
    others k v = o ∧ first M k v t s = some state ∧
    r.lookup k state o = some cell ∧ evaluate cell.request (cell.split y).1

section Instances
variable (t : ℕ) (w : ∀ j, Y j)

def Receipt (q : ℚ) (a : Request F K A) (x : A) : Prop :=
  ∃ k state, first M k w t s = some state ∧ GateReceipt.stream (D.decode k) ∧
    (∀ i e, D.decode k = .post i e → GateReceipt.valid (GatePath.book M s w D t) i e) ∧
    V16Menu.cap D p k = q ∧ ∃ (n : ℕ) (hn : 0 < n) (e : Y k ≃ A × Fin n),
      (e (w k)).1 = x ∧ r.lookup k state (others k w) = some ⟨A,n,hn,e,a⟩

omit [∀ j, Fintype (Y j)] in
theorem before {k : J} {v : ∀ j, Y j} (h : others k v = others k w) :
    first M k v t s = first M k w t s := by
  have e : v = Function.update w k (v k) := by
    funext j
    by_cases hj : j = k
    · subst j
      simp
    · rw [Function.update_of_ne hj]
      exact congrFun h ⟨j,hj⟩
  exact (congrArg (fun x => first M k x t s) e).trans (first_update M k w (v k) t s)

omit [∀ j, Fintype (Y j)] in
theorem recover {q : ℚ} {a : Request F K A} {x : A} (h : Receipt M s r t w q a x) :
    ∃ k, V16Menu.available M s (D:=D) t w k ∧ V16Menu.cap D p k = q ∧
      ∃ n : ℕ, 0 < n ∧ ∃ e : Y k ≃ A × Fin n,
        (e (w k)).1 = x ∧ (index M s r t).test k (others k w) =
          fun y => evaluate a (e y).1 := by
  obtain ⟨k,state,hs,hk,hv,hq,n,hn,e,hx,hl⟩ := h
  refine ⟨k,⟨(mem_keys M k w t s).mpr ⟨state,hs⟩,hk,hv⟩,hq,n,hn,e,hx,?_⟩
  funext y
  apply propext
  constructor
  · rintro ⟨v,u,c,ho,hu,hc,hy⟩
    rw [before M s t w ho,hs] at hu
    cases Option.some.inj hu
    rw [hl] at hc
    cases Option.some.inj hc
    exact hy
  · exact fun hy => ⟨w,state,⟨A,n,hn,e,a⟩,rfl,hs,hl,hy⟩


def Rounds : (k : ℕ) → Vec K k → Vec K k → List (HonestRun.Packet K) → Prop
  | k+1, x, v, f::fs =>
    Receipt M s r t w (HybridLocal.beta p .hybrid) (.quadratic x v f.g) f.challenge ∧
    Rounds k (fold f.challenge x) (fold f.challenge v) fs
  | _, _, _, _ => True

omit [∀ j, Fintype (Y j)] in
theorem roundReads (k : ℕ) (x v : Vec K k) (fs : List (HonestRun.Packet K))
    (h : Rounds M s r t w k x v fs) :
    ∀ f ∈ EndFees.rounds k x v fs,
      At M s (index M s r t) t w (HybridLocal.beta p .hybrid) f.1 f.2 := by
  induction k generalizing fs with
  | zero => simp [EndFees.rounds]
  | succ k ih =>
    cases fs with
    | nil => simp [EndFees.rounds]
    | cons f fs =>
      rw [Rounds] at h
      intro g hg
      rw [EndFees.rounds,List.mem_cons] at hg
      rcases hg with rfl|hg
      · exact recover M s r t w h.1
      · exact ih _ _ _ h.2 _ hg

section Switch
variable {U : Type} {N n i k m Z : ℕ} {o d : WorkNumbers.Stage}
    {a : ReverseBatch.State K U N} {b : Block a n i k m}
    (h : V16Switch.Sheet b o d Z)

def Turn : Prop :=
  ∀ u : Fin 5, ∃ v : V16Switch.TurnTape K N i,
    (DrawLaw.hist _ _ _ u).r v b.tape ∧
    Receipt M s r t w (V16Switch.price p o u) (.turn (freeze h u) u v)
      (IssueTurnKeys.read _ _ _ u b.tape)

omit [∀ j, Fintype (Y j)] in
theorem turnReads (proof : Turn M s r t w h) :
    V16Switch.Reads M s (index M s r t) t w h := by
  intro u
  obtain ⟨v,hv,hr⟩ := proof u
  obtain ⟨j,hj,hq,l,hl,e,hx,he⟩ := recover M s r t w hr
  refine ⟨j,hj,hq,l,hl,e,hx,?_⟩
  exact he.trans (funext fun y => congrFun
    ((prefix_eq (freeze h u) u v b.tape hv).trans (same h u)) (e y).1)

end Switch

section Packet
variable [CharP F p] {c : Config Spec F K p}
    {j : DualJournal.Journal Spec} {h : Streams K} {u : Commit K}
    (a : DualPacket.Item c j h u)

structure Origin : Prop where
  anchor : Receipt M s r t w (HybridLocal.beta p .hybrid)
    (.pair inferInstance (HybridDKT.matrix F c.prime c.coords (addr c j u)) (columns c j u))
    (h.anchor u.root)
  project : Receipt M s r t w (HybridLocal.beta p .hybrid)
    (.project inferInstance (parent c j h u).D (parent c j h u).Y (parent c j h u).z
      a.reply.q₀ a.reply.q) a.reply.w
  sample : Receipt M s r t w (WorkNumbers.sampling HybridLocal.last)
    (.sample a.turns.port a.final.x) a.final.d
  rounds : Rounds M s r t w 8 a.final.x (DualEnd.updated a.final) a.final.fs
  turns : ∀ (hd : a.turns.setup) (hl : V16Concrete.lists a) (ok : a.turns.checked),
    Turn M s r t w (V16Switch.front a.turns hd hl ok) ∧
    Turn M s r t w (V16Switch.back a.turns hd hl ok)

omit [∀ j, Fintype (Y j)] in
theorem linked (h₀ : Origin M s r t w a) :
    V16Concrete.linked (t:=t) M s (index M s r t) w a := by
  refine ⟨⟨recover M s r t w h₀.anchor, recover M s r t w h₀.project,
    recover M s r t w h₀.sample, roundReads M s r t w _ _ _ _ h₀.rounds⟩,?_⟩
  intro hd hl ok
  obtain ⟨left,right⟩ := h₀.turns hd hl ok
  exact ⟨turnReads M s r t w _ left,turnReads M s r t w _ right⟩

end Packet
end Instances

section Docket
variable [CharP F p] {t : ℕ}
    {Ω : Type} [Fintype Ω] (E : Ω ≃ (∀ j, Y j)) (l : Logs Spec Ω)
    (c : Config Spec F K p) (b : Blocks Ω) (a : Messages F K Ω t)

def Source : Prop :=
  ∀ v, ¬ V16Concrete.excluded c b v → ¬ (out l (decode c b a) v).code →
    Ready l.iv (l.logs v) → ∀ e ∈ (out l (decode c b a) v).batch.entries,
      DualPacket.Checks e.item → Origin M s r t (E v) e.item

omit [∀ j, Fintype (Y j)] in
theorem connections (h : Source M s r E l c b a) :
    V16Concrete.connections M s (index M s r t) E l c b a := by
  intro v he hc hr e hm hk
  exact linked M s r t (E v) e.item (h v he hc hr e hm hk)

end Docket

end CST2.V17Register
