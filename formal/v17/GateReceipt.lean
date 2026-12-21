import GateMatch
import WorkNumbers

/-! Appendix B.3. Semantic frame and work records. The type fixes both
full words and the nonce. The byte encoding is a separate map. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.GateReceipt
open GateMatch WorkNumbers
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

abbrev Digest := Fin (2^256)
abbrev Nonce := Fin (2^64)

structure Receipt where
  challenge : Digest
  nonce : Nonce
  digest : Digest

inductive Kind (P : Type)
  | gate (a : P)
  | work (c : Digest) (u : Nonce)
  | post (a : P) (r : Receipt)
  | ordinary
  | idle

def stream {P : Type} : Kind P → Prop
  | .gate _ | .post _ _ | .ordinary => True
  | _ => False

def low (d : Digest) : Nonce := ⟨d.val % 2^64, Nat.mod_lt _ (by decide +kernel)⟩

structure Book (P : Type) (t : ℕ) where
  atKey : Fin t → Kind P
  challenge : P → Digest
  digest : Digest → Nonce → Digest
  rate : P → ℚ × ℕ
  distinct : ∀ i j a r, atKey i = .post a r → atKey j = .post a r → i = j

variable {P : Type} {t : ℕ} (B : Book P t)

def valid (a : P) (r : Receipt) : Prop :=
  B.challenge a = r.challenge ∧ B.digest r.challenge r.nonce = r.digest ∧
  (low r.digest).val < (B.rate a).2

def reaches (i : Fin t) (k : Kind P) : Prop :=
  ∃ j, j < i ∧ B.atKey j = k

def known (i : Fin t) : Prop :=
  ∃ a r, B.atKey i = .post a r ∧ valid B a r ∧ reaches B i (.gate a) ∧
    reaches B i (.work r.challenge r.nonce)

def locate (i : Fin t) (k : Kind P) : Fin t :=
  if h : reaches B i k then Classical.choose h else i

theorem located {i : Fin t} {k : Kind P} (h : reaches B i k) :
    B.atKey (locate B i k) = k := by
  rw [locate,dite_eq_left h]
  exact (Classical.choose_spec h).2

def owner (i : Fin t) := match B.atKey i with
  | .post a _ => locate B i (.gate a)
  | _ => i

def ticket (i : Fin t) := match B.atKey i with
  | .post _ r => locate B i (.work r.challenge r.nonce)
  | _ => i

def nonce (i : Fin t) : Nonce := match B.atKey i with
  | .work _ u => u
  | _ => 0

def label (i : Fin t) : Digest := match B.atKey i with
  | .gate a => B.challenge a
  | .work c _ => c
  | _ => 0

def result (i : Fin t) : Nonce := match B.atKey i with
  | .work c u => low (B.digest c u)
  | _ => 0

def price (i : Fin t) : ℚ × ℕ := match B.atKey i with
  | .gate a => B.rate a
  | _ => (0,0)

def gates := univ.filter (fun i => ∃ a, B.atKey i = .gate a)
def work := univ.filter (fun i => ∃ c u, B.atKey i = .work c u)

theorem witnesses {i : Fin t} (h : known B i) :
    ∃ a r, B.atKey i = .post a r ∧ valid B a r ∧ B.atKey (owner B i) = .gate a ∧
      B.atKey (ticket B i) = .work r.challenge r.nonce := by
  obtain ⟨a,r,hi,hv,hg,hw⟩ := h
  exact ⟨a,r,hi,hv,by simpa only [owner,hi] using located B hg,
    by simpa only [ticket,hi] using located B hw⟩

theorem injective {i j : Fin t} (hi : known B i) (hj : known B j)
    (h : (owner B i,nonce B (ticket B i)) = (owner B j,nonce B (ticket B j))) :
    i = j := by
  obtain ⟨a,⟨c,u,d⟩,ha,⟨hc,hd,_⟩,hg,hw⟩ := witnesses B hi
  obtain ⟨a',⟨c',u',d'⟩,ha',⟨hc',hd',_⟩,hg',hw'⟩ := witnesses B hj
  obtain ⟨ho,hu⟩ := Prod.mk.inj h
  have haeq := Kind.gate.inj (hg.symm.trans ((congrArg B.atKey ho).trans hg'))
  subst a'
  have hce : c = c' := hc.symm.trans hc'
  have hue : u = u' := by simpa only [nonce,hw,hw'] using hu
  subst c'
  subst u'
  have hde : d = d' := hd.symm.trans hd'
  subst d'
  exact B.distinct i j _ _ ha ha'

def path : GateMatch.Path t (2^64) (2^256) where
  keys := univ.filter fun i => stream (B.atKey i)
  gates := gates B
  work := work B
  gateKey := by
    intro i hi
    obtain ⟨a,ha⟩ := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _,by rw [ha]; exact True.intro⟩
  disjoint := by
    apply disjoint_left.mpr
    intro i hi hw
    obtain ⟨a,ha⟩ := (mem_filter.mp hi).2
    obtain ⟨c,u,h⟩ := (mem_filter.mp hw).2
    simp [ha] at h
  label := label B
  nonce := nonce B
  low := result B
  g := fun i => (price B i).2
  η := fun i => (price B i).1
  known := univ.filter (known B)
  post := by
    intro i hi
    obtain ⟨a,r,h,_⟩ := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _,by rw [h]; exact True.intro⟩
  owner := owner B
  ticket := ticket B
  issued := by
    intro i hi
    obtain ⟨a,r,_,⟨hc,hd,hl⟩,hg,hw⟩ := witnesses B (mem_filter.mp hi).2
    refine ⟨mem_filter.mpr ⟨mem_univ _,a,hg⟩,
      mem_filter.mpr ⟨mem_univ _,r.challenge,r.nonce,hw⟩,?_,?_⟩
    · simp only [label,hg,hw,hc]
    · simpa only [result,price,hg,hw,hd] using hl
  fresh := fun _ hi _ hj h => injective B (mem_filter.mp hi).2 (mem_filter.mp hj).2 h

theorem below {a : ℚ} {l : List ℚ} (h : a ∈ l) : a ≤ maximum l := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    change a ≤ max b (maximum l)
    rcases List.mem_cons.mp h with he|he
    · exact he ▸ le_max_left _ _
    · exact (ih he).trans (le_max_right _ _)

theorem fees (r : Profile) (h : ∀ a, B.rate a ∈ etas r ∧ 0 ≤ (B.rate a).1)
    (i : Fin t) (hi : i ∈ (path B).gates) :
    (0 ≤ (path B).η i ∧ (path B).η i ≤ xi r) ∧
    (path B).η i * ((path B).g i : ℚ) / (2^64:ℕ) ≤ alpha r := by
  obtain ⟨a,ha⟩ := (mem_filter.mp hi).2
  change (0 ≤ (price B i).1 ∧ (price B i).1 ≤ _) ∧
    (price B i).1 * ((price B i).2 : ℚ) / (2^64:ℕ) ≤ _
  simp only [price,ha]
  refine ⟨⟨(h a).2,below (List.mem_map_of_mem (f := Prod.fst) (h a).1)⟩,?_⟩
  rw [show ((2^64:ℕ):ℚ) = WorkBudget.H by decide +kernel]
  exact below (List.mem_map_of_mem (f := fun z => z.1*z.2/WorkBudget.H) (h a).1)

end CST2.GateReceipt
#print axioms CST2.GateReceipt.located
#print axioms CST2.GateReceipt.witnesses
#print axioms CST2.GateReceipt.injective
#print axioms CST2.GateReceipt.below
#print axioms CST2.GateReceipt.fees
