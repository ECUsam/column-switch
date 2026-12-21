import GateTiming

/-! A private copy of every touched coordinate suffices for Recall.
The original rule sees only its original state. Even when it reads one
limb of a stream, the proof may remember the whole touched coordinate.
The machine's choices, including repeats and stopping, are unchanged. -/
open Finset Function
open scoped Classical
noncomputable section
namespace CST2.GateRecall
open GateOrder GatePath FreshOrder GateTiming
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000

variable {J P S : Type} [DecidableEq J] {Y : J → Type}
    (M : Machine Y S) (s : S) (D : Codec P Y)

abbrev Memory (Y : J → Type) := (k : J) → Option (Y k)

def record : Machine Y (S × Memory Y) where
  pick z := M.pick z.1
  step z k b := (M.step z.1 k b,update z.2 k (some b))

def start (s : S) : S × Memory Y := (s,fun _ => none)

theorem keys_eq (x : ∀ j, Y j) (n : ℕ) (m : Memory Y) :
    keys (record M) x n (s,m) = keys M x n s := by
  induction n generalizing s m with
  | zero => rfl
  | succ n ih =>
    cases he : M.pick s with
    | none => simp [keys,record,he]
    | some k =>
      rw [keys,keys]
      simp only [show (record M).pick (s,m) = some k from he,he]
      exact congrArg (insert k) (ih (M.step s k (x k)) (update m k (some (x k))))

theorem state_eq (x : ∀ j, Y j) (n : ℕ) (m : Memory Y) :
    (state (record M) x n (s,m)).1 = state M x n s := by
  induction n generalizing s m with
  | zero => rfl
  | succ n ih =>
    cases he : M.pick s with
    | none => simp [state,record,he]
    | some k =>
      rw [state,state]
      simp only [show (record M).pick (s,m) = some k from he,he]
      exact ih _ _

theorem same_pick (x : ∀ j, Y j) (n : ℕ) :
    (record M).pick (state (record M) x n (start s)) = M.pick (state M x n s) :=
  congrArg M.pick (state_eq M s x n _)

theorem same_slot (x : ∀ j, Y j) (n : ℕ) :
    slot (record M) (start s) x D n = slot M s x D n := by
  have e : fresh (record M) (start s) x n = fresh M s x n := by
    funext k
    unfold fresh
    rw [same_pick,show keys (record M) x n (start s) = keys M x n s from keys_eq M s x n _]
  unfold slot
  rw [e]

theorem lookup (x : ∀ j, Y j) (n : ℕ) (m : Memory Y) (k : J) :
    (state (record M) x n (s,m)).2 k =
      if k ∈ keys M x n s then some (x k) else m k := by
  induction n generalizing s m with
  | zero => simp [keys,state]
  | succ n ih =>
    cases he : M.pick s with
    | none => simp [state,keys,record,he]
    | some j =>
      rw [state,keys]
      simp only [show (record M).pick (s,m) = some j from he,he]
      rw [show (record M).step (s,m) j (x j) =
        (M.step s j (x j),update m j (some (x j))) by rfl,ih]
      by_cases hj : k = j
      · subst j
        simp
      · simp [hj]

theorem remembers {n : ℕ} {x y : ∀ j, Y j}
    (h : (history (record M) n (start s)).r x y)
    {k : J} (hk : k ∈ keys (record M) x n (start s)) : x k = y k := by
  have eqk : keys (record M) x n (start s) = keys (record M) y n (start s) :=
    congrArg Prod.fst h
  have eqs : state (record M) x n (start s) = state (record M) y n (start s) :=
    congrArg Prod.snd h
  have hk' : k ∈ keys (record M) y n (start s) := eqk ▸ hk
  unfold start at hk hk' eqs
  rw [keys_eq] at hk hk'
  have he := congrArg (fun z => z.2 k) eqs
  simp only [lookup,hk,hk',ite_true] at he
  exact Option.some.inj he

theorem replay {n : ℕ} {x y : ∀ j, Y j} (h : ∀ k ∈ keys M x n s, x k = y k)
    (m : ℕ) (hm : m ≤ n) : (history M m s).r x y := by
  change snapshot M m s x = snapshot M m s y
  induction n generalizing m s with
  | zero =>
    have he : m = 0 := by omega
    rw [he]
    rfl
  | succ n ih =>
    cases m with
    | zero => rfl
    | succ m =>
      cases he : M.pick s with
      | none => simp [snapshot,state,keys,he]
      | some k =>
        simp only [keys,he,mem_insert] at h
        have hs := ih (M.step s k (x k)) (fun j hj => h j (Or.inr hj)) m (by omega)
        obtain ⟨ha,hb⟩ := Prod.mk.inj hs
        simp only [snapshot,state,keys,he,← h k (Or.inl rfl),ha,hb]

theorem recalls : Recall (record M) (start s) D where
  prior _ _ _ h m hm := replay (record M) (start s) (fun _ hk => remembers M s h hk) m hm.le
  gate _ _ _ h a hk := congrArg (fun b => (D.challenge a b).1) (remembers M s h hk)
  work _ _ _ h c u hk := congrArg (fun b => (D.digest c u b).1) (remembers M s h hk)

end CST2.GateRecall
#print axioms CST2.GateRecall.keys_eq
#print axioms CST2.GateRecall.state_eq
#print axioms CST2.GateRecall.same_pick
#print axioms CST2.GateRecall.same_slot
#print axioms CST2.GateRecall.lookup
#print axioms CST2.GateRecall.remembers
#print axioms CST2.GateRecall.replay
#print axioms CST2.GateRecall.recalls
