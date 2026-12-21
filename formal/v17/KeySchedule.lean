import PadKey
import ReceiptBytes

/-! The absorbing frame grammar of Section 5 and Appendix B.4.
Payloads are already serialized. Fixed-width field strings below have
24 bytes per extension element. Field membership and authentication of
the supplied bytes are checked separately from the framing layer. -/
namespace CST2.KeySchedule
open FramedKey GateReceipt
set_option maxHeartbeats 1500000

abbrev Octet := FramedKey.Byte
abbrev Word (n : ℕ) := {xs : List Octet // xs.length = n}
abbrev Body := {xs : List Octet // xs.length < 256^8}

def put (t : Octet) (x : Body) : Frame := ⟨t,x.val,x.property⟩

def fixed (t : Octet) {n : ℕ} (x : Word n) (h : n < 256^8) : Frame :=
  ⟨t,x.val,x.property.trans_lt h⟩

structure Switch where
  root : Word 32
  cubic : Word 24
  receipt : Receipt
  late : Word 72
  quadratic₁ : Word 48
  quadratic₂ : Word 48

def absorb (x : Switch) : List Frame :=
  [fixed 5 x.root (by decide), fixed 24 x.cubic (by decide),
   ReceiptBytes.receipt x.receipt, fixed 25 x.late (by decide),
   fixed 11 x.quadratic₁ (by decide), fixed 11 x.quadratic₂ (by decide)]

structure Opening where
  profile : Body
  root : Word 32
  anchor : Word 24
  point : Body
  value : Word 24
  head : Body
  switches : List Switch
  terminal : Body
  receipt : Receipt
  authentication : Body
  last : List (Word 48)

def anchorKey (x : Opening) : Key :=
  (.anchor,[put 0 x.profile,fixed 1 x.root (by decide)])

def stem (x : Opening) : List Frame :=
  [put 0 x.profile,⟨1,x.root.val ++ x.anchor.val,by
    rw [List.length_append,x.root.property,x.anchor.property]
    decide⟩,put 2 x.point,fixed 3 x.value (by decide)]

def replies (x : Opening) : List Frame :=
  [put 21 x.head] ++ x.switches.flatMap absorb ++
    [put 8 x.terminal, ReceiptBytes.receipt x.receipt, put 10 x.authentication] ++
    x.last.map (fun g => fixed 11 g (by decide))

def ladder (h : List Frame) : List Frame → List Key
  | [] => []
  | f :: fs => (.opening,h ++ [f]) :: ladder (h ++ [f]) fs

def keys (x : Opening) := anchorKey x :: ladder (stem x) (replies x)

def finalTag (k : Key) : Octet :=
  match k.2.reverse with
  | [] => 0
  | f :: _ => f.tag

def schedule : ℕ → List Octet
  | 0 => []
  | n+1 => [5,24,9,25,11,11] ++ schedule n

theorem ladder_tags (h fs : List Frame) :
    (ladder h fs).map finalTag = fs.map Frame.tag := by
  induction fs generalizing h with
  | nil => rfl
  | cons f fs ih =>
    rw [ladder,List.map_cons,List.map_cons,ih]
    simp [finalTag]

theorem switch_tags (xs : List Switch) :
    (xs.flatMap absorb).map Frame.tag = schedule xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.map_append,ih,List.length_cons,schedule]
    rfl

theorem last_tags (xs : List (Word 48)) :
    (xs.map (fun g => fixed 11 g (by decide))).map Frame.tag =
      List.replicate xs.length 11 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,ih,List.length_cons,List.replicate_succ]
    rfl

theorem order (x : Opening) :
    (keys x).map finalTag =
    [1,21] ++ schedule x.switches.length ++ [8,9,10] ++ List.replicate x.last.length 11 := by
  rw [keys,List.map_cons,ladder_tags,replies,List.map_append,List.map_append,List.map_append,
    switch_tags,last_tags]
  rfl

theorem schedule_length (d : ℕ) : (schedule d).length = 6*d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [schedule,List.length_append,ih]; change 6 + 6*d = _; omega

theorem stream_count (x : Opening) :
    (keys x).length = 2 + 6*x.switches.length + 3 + x.last.length := by
  rw [← List.length_map (f:=finalTag),order,List.length_append,List.length_append,
    List.length_append,schedule_length,List.length_replicate]
  rfl

theorem strictly_later (h fs : List Frame) {k : Key} (hk : k ∈ ladder h fs) :
    k.1 = .opening ∧ h.length < k.2.length := by
  induction fs generalizing h with
  | nil => simp [ladder] at hk
  | cons f fs ih =>
    rw [ladder,List.mem_cons] at hk
    rcases hk with rfl | hm
    · exact ⟨rfl, by simp⟩
    · obtain ⟨ha,hb⟩ := ih _ hm
      exact ⟨ha,lt_trans (by simp) hb⟩

theorem ladder_nodup (h fs : List Frame) : (ladder h fs).Nodup := by
  induction fs generalizing h with
  | nil => exact List.nodup_nil
  | cons f fs ih =>
    rw [ladder,List.nodup_cons]
    exact ⟨fun hmem => (Nat.lt_irrefl _ (strictly_later _ _ hmem).2),ih _⟩

theorem distinct (x : Opening) : (keys x).Nodup := by
  rw [keys,List.nodup_cons]
  refine ⟨?_,ladder_nodup _ _⟩
  intro hm
  have h := (strictly_later _ _ hm).1
  cases h

/-- In particular repeated tag 11 and terminal folds are distinct
after framing and padding, even if the two coefficient strings coincide. -/
theorem streams (l : Label) (x : Opening) (j : ℕ) :
    ((keys x).map (fun k => PadKey.reversePath l (k,j))).Nodup := by
  exact (distinct x).map (fun _ _ h => (Prod.mk.inj (PadKey.reversePath_inj l h)).1)

theorem setup_disjoint (l : Label) (x : Opening) (fs : List Frame)
    {k : Key} (hk : k ∈ keys x) (i j : ℕ) :
    PadKey.reversePath l ((.setup,fs),i) ≠ PadKey.reversePath l (k,j) := by
  intro he
  have hd : Domain.setup = k.1 := congrArg Prod.fst (Prod.mk.inj (PadKey.reversePath_inj l he)).1
  rw [keys,List.mem_cons] at hk
  rcases hk with rfl | hm
  · cases hd
  · cases hd.trans (strictly_later _ _ hm).1

end CST2.KeySchedule
#print axioms CST2.KeySchedule.ladder_tags
#print axioms CST2.KeySchedule.switch_tags
#print axioms CST2.KeySchedule.last_tags
#print axioms CST2.KeySchedule.order
#print axioms CST2.KeySchedule.schedule_length
#print axioms CST2.KeySchedule.stream_count
#print axioms CST2.KeySchedule.strictly_later
#print axioms CST2.KeySchedule.ladder_nodup
#print axioms CST2.KeySchedule.distinct
#print axioms CST2.KeySchedule.streams
#print axioms CST2.KeySchedule.setup_disjoint
