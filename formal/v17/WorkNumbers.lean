import WorkBudget

/-! Appendix B.5. Closed exact-arithmetic certificates for the nine
profiles of Table 4. These data supply numerical charges. Connecting
each semantic event to its charge is separate from this computation. -/
open CST2.WorkBudget
namespace CST2.WorkNumbers
set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

/-- Code length, source length, threshold, list cap, draws and gate. -/
structure Stage where
  n : ℕ
  k : ℕ
  T : ℕ
  L : ℕ
  s : ℕ
  g : ℕ

/-- The prime is squared in packed mode before taking the cubic extension.
The last stage is separate because its gate has no crossing charge. -/
structure Profile where
  packed : Bool
  prime : ℕ
  head : Stage
  middle : List Stage
  last : Stage
  setup : ℚ

def p79 : Profile :=
  ⟨false, 18446744069414584321,
   ⟨262144,32768,99514,220000,79,80854648116131⟩,
   [⟨32768,4096,8192,2426,55,61912810871891⟩,
    ⟨16384,512,1024,36458,28,252768709128434⟩],
   ⟨8192,64,128,276944,19,1142167875243927⟩, 24/2^160 + 10/2^147⟩

def fast (p : ℕ) : Profile :=
  ⟨true,p,⟨262144,32768,92714,2530,78,7611029118408539⟩,
   [⟨32768,4096,8192,2426,58,3948581153541897⟩,
    ⟨16384,512,1024,36458,30,60930215699414710⟩],
   ⟨8192,64,160,3754,21,42407328622253156⟩, 24/2^160⟩

def block (p : ℕ) : Profile :=
  { fast p with
    head := ⟨262144,32768,98424,2455,83,7611029118408539⟩
    setup := 24/2^160 + 1/2^165 }

def swift (p : ℕ) : Profile :=
  ⟨true,p,⟨65536,16384,35714,2530,134,7611029118408539⟩,
   [⟨32768,2048,8932,2530,62,3948581153541897⟩],
   ⟨8192,256,1580,2530,51,60930215699414710⟩, 3/2^165⟩

def dense16 (p : ℕ) : Profile :=
  ⟨true,p,⟨65536,16384,32318,2530,115,7611029118408539⟩,
   [⟨32768,2048,7800,2530,57,3948581153541897⟩],
   ⟨8192,256,1362,2530,47,60930215699414710⟩, 3/2^164⟩

def profiles : List Profile :=
  [p79, fast 2013265921, fast 2130706433, block 2013265921, block 2130706433,
   swift 2013265921, swift 2130706433, dense16 2013265921, dense16 2130706433]

def q (r : Profile) : ℕ :=
  if r.packed then r.prime^2 else r.prime

def Q (r : Profile) : ℚ := (q r : ℚ)^3

def m (r : Profile) : ℚ :=
  if r.packed then 7*2^53 else ((q r : ℚ)-1)/3

def σ (r : Profile) : ℚ :=
  1 - ((r.head.n:ℚ)-r.head.T)/q r

def J (r : Profile) : ℕ :=
  r.head.L * q r / (q r - (r.head.n - r.head.T))

def A (r : Profile) : ℚ :=
  (r.head.L:ℚ) * q r / σ r

def pairsQ (n : ℕ) : ℚ := (n:ℚ)*((n:ℚ)-1)/2

theorem pairsQ_eq (n : ℕ) : pairsQ n = (n.choose 2 : ℚ) := by
  rw [Nat.cast_choose_two]
  rfl

/-- The paper uses (20,15) as the conservative exponents in all nine
profiles, including the native Goldilocks setup. -/
def anc (r : Profile) : ℚ :=
  20 * pairsQ (J r)/Q r + 15*A r^3/(Q r*m r*(m r-1)*(m r-r.head.n))

def proj (r : Profile) : ℚ :=
  (2*J r + m r)/Q r + (r.head.L:ℚ)/(σ r*(q r:ℚ)^4) + 2*A r/Q r^2

def sampling (s : Stage) : ℚ :=
  (((s.T : ℚ)-1)/s.n)^s.s

def etas (r : Profile) : List (ℚ × ℕ) :=
  ((r.head :: r.middle).map (fun s =>
    (sampling s + 28/Q r + 16/K, s.g))) ++ [(sampling r.last,r.last.g)]

def maximum (l : List ℚ) : ℚ := l.foldr max 0

def xi (r : Profile) : ℚ := maximum ((etas r).map Prod.fst)

def alpha (r : Profile) : ℚ := maximum ((etas r).map (fun x => x.1*x.2/H))

def factor (r : Profile) (s : Stage) : ℚ :=
  if r.packed then (if s.k = 64 then 5/512 else 1/128) else 1

def fees (r : Profile) (s : Stage) : List ℚ :=
  [pairsQ s.L * (8*(s.k:ℚ)+1)/Q r + 11/(32*K),
   (2^60*factor r s + 2 + 4*s.L)/Q r + 9/(32*K),
   (2^60*factor r s + 2 + 2*s.L)/Q r + 9/(32*K),
   (3*2^61*factor r s + 2 + 2*s.L)/Q r]

def beta (r : Profile) : ℚ :=
  maximum ([anc r,proj r,1/Q r,2/Q r] ++ (r.middle ++ [r.last]).flatMap (fees r))

def valid (r : Profile) : Bool :=
  decide (J r = r.head.L ∧ 0 < σ r ∧ (r.head.n:ℚ) < m r ∧ 0 ≤ r.setup ∧
    0 ≤ xi r ∧ 0 ≤ alpha r ∧ 0 ≤ beta r ∧ K * alpha r ≤ 874/1000 ∧
    K * beta r < 375000001/1000000000 ∧
    cost 1 (2^128) r.setup (alpha r) (beta r) (xi r) < 875020/1000000 ∧
    cost 1 (2^127) r.setup (alpha r) (beta r) (xi r) < 875000001/1000000000 ∧
    cost (2^127+1) (2^128) r.setup (alpha r) (beta r) (xi r) < 875000001/1000000000)

theorem checked : profiles.all valid = true := by decide +kernel

theorem certificate {r : Profile} (hr : r ∈ profiles) :
    0 ≤ r.setup ∧ 0 ≤ xi r ∧ 0 ≤ alpha r ∧ 0 ≤ beta r ∧ K * alpha r ≤ 874/1000 ∧
    K * beta r < 375000001/1000000000 ∧
    cost 1 (2^128) r.setup (alpha r) (beta r) (xi r) < 875020/1000000 ∧
    cost 1 (2^127) r.setup (alpha r) (beta r) (xi r) < 875000001/1000000000 ∧
    cost (2^127+1) (2^128) r.setup (alpha r) (beta r) (xi r) < 875000001/1000000000 := by
  have h := List.all_eq_true.mp checked r hr
  unfold valid at h
  exact (of_decide_eq_true h).2.2.2

theorem main {r : Profile} {loss : ℚ} {t : ℕ} (hr : r ∈ profiles)
    (ht : 1 ≤ t) (htK : t ≤ 2^128)
    (h : loss ≤ r.setup + t * max (alpha r) (beta r + a t + b t (xi r))) :
    loss < (875020/1000000)*t/K := by
  obtain ⟨hs,hx,_,_,_,_,hc,_⟩ := certificate hr
  exact finish ht htK hs hx h hc

theorem sharper {r : Profile} {loss : ℚ} {t : ℕ} (hr : r ∈ profiles)
    (ht : 1 ≤ t) (htK : t ≤ 2^128)
    (h : loss ≤ r.setup + t * max (alpha r) (beta r + a t + b t (xi r))) :
    loss < (875000001/1000000000)*t/K := by
  obtain ⟨hs,hx,_,_,_,_,_,hlo,hhi⟩ := certificate hr
  exact split_bound ht htK hs hx h hlo hhi


/-- A single application combines the numerical profile, path constraints
and an upper bound by setup plus the three expected event charges. -/
theorem certified {r : Profile} {loss : ℚ} {t : ℕ} {Ω : Type} [Fintype Ω]
    (hr : r ∈ profiles) (ht : 1 ≤ t) (htK : t ≤ 2^128)
    (p : Ω → ℚ) (D M N U P : Ω → ℕ)
    (hp : ∀ w, 0 ≤ p w) (hp1 : ∑ w, p w = 1) (hn : ∀ w, N w ≤ P w)
    (hc : ∀ w, M w + P w + U w + D w ≤ t)
    (hl : loss ≤ r.setup + ∑ w, p w * (tree (M w) (N w) (U w) + sponge t (P w) +
      (alpha r * D w + (beta r + b t (xi r)) * N w))) :
    loss < (875000001/1000000000)*t/K := by
  obtain ⟨_,hx,ha,hb,_⟩ := certificate hr
  exact sharper hr ht htK (composition p D M N U P hp hp1 ht htK ha hb hx hn hc hl)

theorem streams {r : Profile} {loss : ℚ} {t : ℕ} {Ω : Type} [Fintype Ω]
    (hr : r ∈ profiles) (ht : 1 ≤ t) (htK : t ≤ 2^128)
    (p : Ω → ℚ) (D M N U P : Ω → ℕ)
    (hp : ∀ w, 0 ≤ p w) (hp1 : ∑ w, p w = 1) (hn : ∀ w, N w ≤ P w)
    (hc : ∀ w, M w + P w + U w + D w ≤ t)
    (hl : loss ≤ r.setup + ∑ w, p w * (tree (M w) (N w) (U w) +
      (alpha r * D w + (beta r + b t (xi r)) * N w))) :
    loss < (875000001/1000000000)*t/K := by
  obtain ⟨_,hx,ha,hb,_⟩ := certificate hr
  exact sharper hr ht htK (independent p D M N U P hp hp1 ht htK ha hb hx hn hc hl)

end CST2.WorkNumbers
#print axioms CST2.WorkNumbers.pairsQ_eq
#print axioms CST2.WorkNumbers.checked
#print axioms CST2.WorkNumbers.certificate
#print axioms CST2.WorkNumbers.main
#print axioms CST2.WorkNumbers.sharper
#print axioms CST2.WorkNumbers.certified
#print axioms CST2.WorkNumbers.streams
