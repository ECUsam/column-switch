import DualWorkScan

/-! The three CST3 Hybrid work checks. The transcript absorbs a tag-9
frame containing the pre-gate challenge, the eight nonce bytes and the
complete work digest. The state-to-byte embedding and challenge stream
are fixed by the caller. The checker uses the actual compression log. -/
open scoped Classical
noncomputable section
namespace CST2.DualWork
open HybridExperiment HybridTargets HybridRawWire FramedKey
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500

def threshold (i : Fin 3) : ℕ :=
  if i.val = 0 then (HybridLocal.first .hybrid).g
  else if i.val = 1 then HybridLocal.middle.g else HybridLocal.last.g

theorem thresholds :
    threshold 0 = 8083118338527113 ∧ threshold 1 = 4047105660233115 ∧
    threshold 2 = 13428962011874402 := by decide +kernel

def low (d : Digest) := readLE (d.val.take 8)
def body (u : Work) (d : Digest) := u.1.val ++ (le 8 u.2.val ++ d.val)

theorem size (u : Work) (d : Digest) : (body u d).length = 72 := by
  simp [body,u.1.property,le_length,d.property]

def frame (u : Work) (d : Digest) : Frame :=
  ⟨9,body u d,by rw [size]; decide⟩

def post (before : List Frame) (u : Work) (d : Digest) : Key :=
  (.opening,before ++ [frame u d])

theorem separateBody {u u' : Work} {d d' : Digest} (h : body u d = body u' d') :
    u = u' ∧ d = d' := by
  obtain ⟨hc,hr⟩ := List.append_inj h (u.1.property.trans u'.1.property.symm)
  obtain ⟨hn,hd⟩ := List.append_inj hr ((le_length 8 _).trans (le_length 8 _).symm)
  exact ⟨Prod.ext (Subtype.ext hc) (Fin.ext (le_inj u.2.isLt u'.2.isLt hn)),Subtype.ext hd⟩

theorem separateKey (l : Label) {a b : List Frame} {u u' : Work} {d d' : Digest}
    (h : encode l (post a u d) = encode l (post b u' d')) :
    a = b ∧ u = u' ∧ d = d' := by
  have he : a ++ [frame u d] = b ++ [frame u' d'] := congrArg Prod.snd (encode_inj l h)
  have len := congrArg List.length he
  simp only [List.length_append,List.length_cons,List.length_nil,Nat.add_right_cancel_iff] at len
  obtain ⟨ha,hf⟩ := List.append_inj he len
  exact ⟨ha,separateBody (congrArg Frame.body (List.cons.inj hf).1)⟩

structure Ticket where
  before : List Frame
  input : Work
  digest : Digest

def Ticket.key (k : Ticket) := post k.before k.input k.digest

structure Bundle where
  codec : State ↪ Digest
  challenge : Key → Digest
  ticket : Fin 3 → Ticket

variable {Ω X Spec : Type} [Fintype Ω] {p t : ℕ}
    {g : Gates Ω p t .hybrid} (b : Bundle) (v : View Spec X g) (w : Ω)

def Bundle.finalAt (i : Fin 3) : Query := finishAt v w (b.ticket i).input

def Bundle.checked : Prop :=
  ∀ i, let k := b.ticket i
       (∃ xs f, k.before = xs ++ [f] ∧ f.tag = (if i.val = 2 then 8 else 24)) ∧
       k.input.1 = b.challenge (.opening,k.before) ∧
       (v.iv,start k.input) ∈ v.queries w ∧ b.finalAt v w i ∈ v.queries w ∧
       b.codec ((v.logs w).compress (b.finalAt v w i)) = k.digest ∧
       low k.digest < threshold i

def Bundle.accept : Prop :=
  b.checked v w ∧ ∀ i,
    arrival (v.queries w) (v.iv,start (b.ticket i).input) <
      arrival (v.queries w) (b.finalAt v w i)

theorem Bundle.ordered (ok : HybridTargetsFrame.Ready v.iv (v.logs w))
    (ha : b.checked v w) : b.accept v w := by
  refine ⟨ha,fun i => ?_⟩
  obtain ⟨_,_,hs,hf,_,_⟩ := ha i
  exact (chronological v w ok _ hs hf).2.1

def rebuild (codec : State ↪ Digest) (before : List Frame) (y : Query) : Option Key :=
  (recoverAt v w y).map (fun u => post before u (codec ((v.logs w).compress y)))

def Bundle.read (i : Fin 3) : Option Key :=
  rebuild v w b.codec (b.ticket i).before (b.finalAt v w i)

def Bundle.replay : Prop :=
  ∀ i, let y := b.finalAt v w i
       b.read v w i = some (b.ticket i).key ∧
       recoverAt v w y = some (b.ticket i).input ∧
       (∀ u, earlier v w y u → u = (b.ticket i).input) ∧
       low (b.codec ((v.logs w).compress y)) < threshold i

theorem Bundle.restore (hr : Receipts v w) (ha : b.accept v w) : b.replay v w := by
  intro i
  obtain ⟨_,_,hs,hf,he,hl⟩ := ha.1 i
  have hu : earlier v w (b.finalAt v w i) (b.ticket i).input := ⟨hs,ha.2 i,rfl⟩
  obtain ⟨read,uq⟩ := restoreInput v w hr _ hf _ hu
  refine ⟨?_,read,uq,?_⟩
  · unfold Bundle.read rebuild
    rw [read,Option.map_some,he]
    rfl
  · exact he.symm ▸ hl

theorem Bundle.keys (h : b.replay v w) (i : Fin 3) :
    b.read v w i = some (b.ticket i).key := (h i).1

theorem Bundle.restored (ok : HybridTargetsFrame.Ready v.iv (v.logs w))
    (ha : b.checked v w) : b.replay v w :=
  b.restore v w (HybridExperiment.replay v w ok).2 (b.ordered v w ok ha)

end CST2.DualWork
