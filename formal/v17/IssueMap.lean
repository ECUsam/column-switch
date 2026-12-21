import IssueMapPath

/-! Promote an assembled opening to a larger supply. The entire
erased packet, including the archive indexed by its head, stays fixed. -/
open scoped Classical
noncomputable section
namespace CST2.IssueMap
open FlowEmitBase FlowNeedBase FlowEmit TensorProfile GeneratedSetup
set_option maxHeartbeats 3000000
set_option maxRecDepth 11500

variable {J : Type} {Q Q' : Supply J} (ext : Extends Q Q')
    {S B R F L C : Type} [Field F] [Fintype F]
    [Field L] [Algebra F L] [Fintype L] [Fintype C]
    {a b p T : ℕ} {G : Fin 65536 → Fin 16384 → F} {u : Family} {x : World F u}

def header (i : Input Q F L C a b G T) : Input Q' F L C a b G T :=
  ⟨i.width,i.visible,i.addr,i.Y,lift ext i.z,i.v,i.q₀,i.q,lift ext i.w,i.star,
    i.val,i.view,i.answer,i.count,IssueMapPath.built ext i.tail⟩

theorem header_same (i : Input Q F L C a b G T) :
    input (header ext i) = input i :=
  congrArg (fun path =>
    (⟨i.width,i.visible,i.addr,i.Y,i.z.value,i.v,i.q₀,i.q,i.w.value,i.star,
      i.val,i.view,i.answer,i.count,path⟩ : HeadRead.Input F L C a b G T))
    (IssueMapPath.same ext i.tail)

def packet (v : Packet Q S B R F L C a b p u x) : Packet Q' S B R F L C a b p u x :=
  ⟨header ext v.header,
    Eq.ndrec (motive:=fun i => HeadAuth.Archive S B i) v.archive (header_same ext v.header).symm,
    v.tail⟩

theorem archive_same
    {h h' : HeadRead.Input F L C a b (OpeningFile.matrix F u x) (profile u p).head.T}
    (e : h = h') (z : HeadAuth.Archive S B h) (tail : List (OpeningFile.Request S B R)) :
    (⟨h',Eq.ndrec (motive:=fun i => HeadAuth.Archive S B i) z e,tail⟩ :
      OpeningFile.Packet S B R F L C a b p u x) = ⟨h,z,tail⟩ := by
  subst h'
  rfl

theorem same (v : Packet Q S B R F L C a b p u x) :
    emit (packet ext v) = emit v :=
  archive_same (u:=u) (p:=p) (x:=x) (header_same ext v.header).symm v.archive v.tail
end CST2.IssueMap
#print axioms CST2.IssueMap.header_same
#print axioms CST2.IssueMap.archive_same
#print axioms CST2.IssueMap.same
