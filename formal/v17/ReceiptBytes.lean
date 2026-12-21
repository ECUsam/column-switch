import FramedKey
import GateReceipt

/-! Byte-level form of the work request and the post-gate absorption.
The prefix is arbitrary. Equality of post keys forces equality of both
the complete predecessor key and the three receipt fields. -/
namespace CST2.ReceiptBytes
open FramedKey GateReceipt
set_option maxRecDepth 5000

def payload (r : Receipt) : List FramedKey.Byte :=
  le 32 r.challenge.val ++ (le 8 r.nonce.val ++ le 32 r.digest.val)

theorem payload_length (r : Receipt) : (payload r).length = 72 := by
  simp [payload,le_length]

theorem payload_inj : Function.Injective payload := by
  rintro ⟨c,u,d⟩ ⟨c',u',d'⟩ h
  change le 32 c.val ++ (le 8 u.val ++ le 32 d.val) =
    le 32 c'.val ++ (le 8 u'.val ++ le 32 d'.val) at h
  obtain ⟨hc,ht⟩ := List.append_inj h ((le_length _ _).trans (le_length _ _).symm)
  obtain ⟨hu,hd⟩ := List.append_inj ht ((le_length _ _).trans (le_length _ _).symm)
  have h₁ : c = c' := Fin.ext (le_inj (n:=32) c.isLt c'.isLt hc)
  have h₂ : u = u' := Fin.ext (le_inj (n:=8) u.isLt u'.isLt hu)
  have h₃ : d = d' := Fin.ext (le_inj (n:=32) d.isLt d'.isLt hd)
  rw [h₁,h₂,h₃]

def request (cu : Digest × Nonce) : List FramedKey.Byte :=
  le 32 cu.1.val ++ (le 8 cu.2.val ++ List.replicate 24 0)

theorem request_length (cu : Digest × Nonce) : (request cu).length = 64 := by
  simp [request,le_length]

theorem request_inj : Function.Injective request := by
  intro x y h
  unfold request at h
  obtain ⟨hc,ht⟩ := List.append_inj h ((le_length _ _).trans (le_length _ _).symm)
  exact Prod.ext (Fin.ext (le_inj (n:=32) x.1.isLt y.1.isLt hc))
    (Fin.ext (le_inj (n:=8) x.2.isLt y.2.isLt (List.append_cancel_right ht)))

def receipt (r : Receipt) : Frame :=
  ⟨9,payload r, by rw [payload_length]; decide⟩

def post (l : Label) (x : Key × Receipt) : List FramedKey.Byte :=
  encode l (x.1.1,x.1.2 ++ [receipt x.2])

theorem post_inj (l : Label) : Function.Injective (post l) := by
  rintro ⟨⟨d,a⟩,r⟩ ⟨⟨e,b⟩,s⟩ h
  unfold post at h
  obtain ⟨hd,ha⟩ := Prod.mk.inj (encode_inj l h)
  change a ++ [receipt r] = b ++ [receipt s] at ha
  have hl : a.length = b.length := by simpa using congrArg List.length ha
  obtain ⟨he,hf⟩ := List.append_inj ha hl
  have hr : r = s := payload_inj (congrArg Frame.body (List.cons.inj hf).1)
  exact Prod.ext (Prod.ext hd he) hr

end CST2.ReceiptBytes
#print axioms CST2.ReceiptBytes.payload_length
#print axioms CST2.ReceiptBytes.payload_inj
#print axioms CST2.ReceiptBytes.request_length
#print axioms CST2.ReceiptBytes.request_inj
#print axioms CST2.ReceiptBytes.post_inj
