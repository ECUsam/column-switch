import StreamFork

/-! A global stream assignment for raw interactive programs. Every
reachable registered address reads its own rate, including queries
selected adaptively. Other draws use an independent auxiliary factor.
Inverse draws provably create no new traced path. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.StreamBuild
open StreamAssign StreamDraw StreamFork OnlineCells PermLog PermOnline
open PermProgram PermCells PermCoordinates RawTrace
set_option maxHeartbeats 3200000
set_option maxRecDepth 6100

variable {W R D I : Type} [Fintype R] [Fintype D] [Zero R] [Zero D]
  {t : ℕ} {mix : R → R ≃ R} {G : Log R D} {path : I → List R}
  {c z : Program (R × D) W}

theorem immediate (w : W)
    (emit : ∀ {Ω : Type} {s : Finset Ω} {out : Ω → W} {logs : Ω → Log R D},
      (∀ u ∈ s, out u = w ∧ logs u = G) → Run mix t out logs G c s) :
    Size mix path t G c := by
  refine ⟨1,by decide,?_⟩
  intro U K V _ rec
  refine ⟨fun _ => w,fun _ => G,emit (fun _ _ => ⟨rfl,rfl⟩),?_⟩
  exact fun u hu i a ha => rec.fixed i a ha u hu

theorem more (h : Size mix path t G z)
    (extend : ∀ {Ω : Type} {s : Finset Ω} {out : Ω → W} {logs : Ω → Log R D},
      Run mix t out logs G z s → Run mix t out logs G c s) :
    Size mix path t G c := by
  obtain ⟨n,hn,ok⟩ := h
  refine ⟨n,hn,?_⟩
  intro U K V hv rec
  obtain ⟨out,logs,r,a⟩ := ok U K V hv rec
  exact ⟨out,logs,extend r,a⟩

variable [Nonempty W] (hr : Fintype.card R = 2^1344) (hd : Fintype.card D = 2^256)
  (ht : t ≤ 2^128) (inj : Function.Injective path)
  {next : R × D → Program (R × D) W} {x y : R × D} {cut : W}
  (hp : G.card < t) (hg : Good mix G)

include inj in
theorem via_slot (hx : ¬known G x) {i : I} (hit : Last mix G x (path i))
    (ih : ∀ y, 0 < (forward hr hd hp ht hg x).model.mass y →
      Size mix path t (insert (x,y) G) (next y)) :
    Size mix path t G (.ask x cut next) := by
  obtain ⟨f,hf⟩ := choose_sizes (next:=next) (g:=fun y => insert (x,y) G) ih
  refine ⟨∏ y, f y,prod_pos fun a _ => (hf a).1,?_⟩
  intro U K V hv rec
  have hl := law hr hd hp ht hg rec hx hit
  refine StreamFork.join (next:=next) (g:=fun y => insert (x,y) G) _ ?_
    (fun branches => .ask hr hd hp ht hg hx _ hl branches)
  intro y hy
  have pos := positive hl hy
  have h := (continue_at hr hd hp ht hg rec inj hx hit hy).2
  let f₀ := fun v : I → Slot R D =>
    output (valid hr hd hp ht hg (right_card mix hg)) (v i)
  have e : child (K ×ˢ V) (draw hr hd hp ht hg i) y = child K f₀ y ×ˢ V :=
    StreamFork.left K V f₀ y
  rw [e] at h ⊢
  exact (hf y).2 pos U _ V (dvd_trans (dvd_prod_of_mem f (mem_univ y)) hv) h

include inj in
theorem ask (hx : ¬known G x)
    (ih : ∀ y, 0 < (forward hr hd hp ht hg x).model.mass y →
      Size mix path t (insert (x,y) G) (next y)) :
    Size mix path t G (.ask x cut next) := by
  by_cases hit : ∃ i, Last mix G x (path i)
  · obtain ⟨i,hi⟩ := hit
    exact via_slot hr hd ht inj hp hg hx hi ih
  refine private_fork (next:=next) (fun y => insert (x,y) G)
    (sample_forward hr hd hp ht hg x) ih ?_
    (fun ans hl b => .ask hr hd hp ht hg hx ans hl b)
  intro y pos
  refine ⟨subset_insert ..,?_⟩
  intro i z tr
  rcases split_path mix (forward_ok hr hd hp ht hg hx pos).2.2 tr with old|new
  · exact old
  · exact (hit ⟨i,new.2.2⟩).elim

theorem invert (hy : ¬seen G y)
    (ih : ∀ x, 0 < (backward hr hd hp ht hg).model.mass x →
      Size mix path t (insert (x,y) G) (next x)) :
    Size mix path t G (.invert y cut next) := by
  refine private_fork (next:=next) (fun x => insert (x,y) G)
    (sample_inverse hr hd hp ht hg) ih ?_
    (fun ans hl b => .invert hr hd hp ht hg hy ans hl b)
  intro x pos
  have dead := (backward_ok hr hd hp ht hg hy pos).2.2
  refine ⟨subset_insert ..,?_⟩
  intro i z tr
  rcases split_path mix (x:=x) (y:=y) (fun h => (dead h).elim) tr with old|new
  · exact old
  · exact (dead (live new.2.2)).elim

include hr hd ht inj in
theorem build (c : Program (R × D) W) (hg : Good mix G) :
    Size mix path t G c := by
  induction c generalizing G with
  | done w => exact immediate w (fun h => .done h)
  | coin k next ih =>
    exact private_fork (next:=next) (fun _ => G) (PermRational.sampled k)
      (fun a _ => ih a hg) (fun _ _ => ⟨Subset.rfl,fun _ _ h => h⟩)
      (fun ans law b => .coin ans law b)
  | ask x cut next ih =>
    by_cases hx : known G x
    · obtain ⟨⟨a,b⟩,h,e⟩ := mem_image.mp hx
      change a = x at e
      subst a
      exact more (ih b hg) (fun r => .replay h r)
    by_cases small : G.card < t
    · exact ask hr hd ht inj small hg hx
        (fun y pos => ih y (forward_ok hr hd small ht hg hx pos).1)
    · exact immediate cut (fun h => .capped hx (not_lt.mp small) h)
  | invert y cut next ih =>
    by_cases hy : seen G y
    · obtain ⟨⟨a,b⟩,h,e⟩ := mem_image.mp hy
      change b = y at e
      subst b
      exact more (ih a hg) (fun r => .reverse h r)
    by_cases small : G.card < t
    · exact invert hr hd ht small hg hy
        (fun x pos => ih x (backward_ok hr hd small ht hg hy pos).1)
    · exact immediate cut (fun h => .limited hy (not_lt.mp small) h)

end CST2.StreamBuild
#print axioms CST2.StreamBuild.immediate
#print axioms CST2.StreamBuild.more
#print axioms CST2.StreamBuild.via_slot
#print axioms CST2.StreamBuild.ask
#print axioms CST2.StreamBuild.invert
#print axioms CST2.StreamBuild.build
