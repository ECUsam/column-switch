# Low512 with indexed setup and seven final differences

This note specifies the changes to the [full-column argument](../paper/soundness.tex).
The two changes concern how the public code is sampled and how the final
authentication is transmitted. They leave the row projection, the three
4/2/2 switches and the six terminal quadratic rounds intact.

## Claim and experiment

Fix one row of the table below, the public 64-bit seed, the parameter
format, the transcript identifier and the hash domains before any oracle
access. Use the Low512 degree-six EAA base and the three tail codes of
[the code analysis](../paper/codes.tex). In the same classical experiment
as the paper, including the cost of actual setup accesses, the bound is

$$
\Pr[\mathsf{Bad}] < 0.875002\,t/2^{128},\qquad 1\le t\le 2^{128}.
$$

The result is per fixed configuration, conditional on the code and
folding lemmas cited below. It also implies the paper's looser
$0.875020$ coefficient. The work thresholds below are strict upper
bounds on the little-endian 64-bit prefix of each gate digest.

| Draws in table order | Gate 0 | Gate 1 | Gate 2 | Gate 3 | Mean serial trials |
|---|---:|---:|---:|---:|---:|
| 79/55/28/19 | 80854648116131 | 61912810871891 | 252768709128434 | 1142167875243927 | 615,223.50 |
| 79/56/28/19 | 80854648116131 | 247635824470756 | 252768709128434 | 1142167875243927 | 391,767.79 |
| 78/55/28/19 | 30694920175042 | 61912810871891 | 252768709128434 | 1142167875243927 | 988,047.10 |

The last column sums $2^{64}/h_i$ under independent, untruncated
geometric trials. Parallel workers may compute extra digests. All
distinct oracle inputs actually queried count in the security experiment.

Write $q=2^{64}-2^{32}+1$, $Q=q^3$, $H=2^{64}$, $K_*=2^{128}$,
$C=2^{256}$ and $V=2^{1344}$. The model supplies both directions of a
public ideal permutation on 1600 bits. Tree and work inputs occupy
disjoint domains of an independent 256-bit random oracle. Charge
$M+D+P+U\le t$ on every execution for distinct tree inputs, distinct
work inputs, distinct permutation entries in either direction and
external registrations. Include preprocessing, failed attempts and
verification. An incomplete verification cannot succeed.

Freeze a partial table for each specification and root at its first
external registration or before the first block of any relevant
challenge prefix containing it, whichever comes first. This includes
descendants queried before their ancestors. Use only canonical leaves
whose paths are present in the ordered tree log at that time. For the
commitment $(R,v)$, the extracted matrix must be the unique matrix
agreeing on at least 99,514 complete head columns of that snapshot and
having anchor tag $v$. The event $\mathsf{Bad}$ is an accepted opening
without this unique extracted matrix, or an accepted evaluation inconsistent
with it. Extraction starts after acceptance, and a nearby matrix need
not re-encode to the same root.

## Independent streams and the public code

The common setup prefix starts with the 32-byte SHA3-256 digest of
the ASCII label **column-benchmark/setup-indexed-v1** padded with 136
zero bytes. The digest and the 32-byte configuration identifier are
fixed public constants in the ideal-permutation analysis. Every frame
contains a one-byte tag, an eight-byte little-endian payload length and
the payload. Absorb the little-endian seed with tag 1 and the final
configuration identifier with tag 2. From this same prefix, instantiate
each stream by absorbing tag 3 with six bytes
$(\mathrm{kind}_{8},\mathrm{stage}_{8},\mathrm{LE32}(\mathrm{index}))$.
The identifier must bind the indexed setup version and schedule and be
computable without looking at any expanded code entries.

| Kind, stage, index | Content in draw order | Number of streams |
|---|---|---:|
| 0, 0, 0 | EAA shuffle, nonzero weights, permutation, nonzero diagonal, then the three tail slope arrays | 1 |
| 1, 0, page | 21 accepted head slopes in the concatenation of the six layers, starting at offset $21\,\mathrm{page}$ | 12,288 |
| 2, $i$, $j$ | Mixed generator row $j$ of tail $i$, for $1\le i\le3$ and $0\le j<n_i$ | 57,344 |

Head pages are numbered from zero across layer boundaries. For each
tail of width $w=36,30,26$, respectively, read $2w$ bytes as $w$
little-endian 16-bit words. Mask each with $n_i-1$. These are independent
uniform mother indices because $n_i=32768,16384,8192$ divides $2^{16}$.
From the very next byte read little-endian 64-bit words until $w$
coefficients have been accepted. Keep values below $q$, including zero.
Extra words after a rejection come from the same stream. The same
rule supplies slopes. EAA weights and diagonal entries additionally
exclude zero. For a shuffle range of size $a$, accept a word $x$ if
$x\ge 2^{64}\bmod a$ and return $x\bmod a$.

In the independent-stream experiment every complete framed key has an
independent uniform byte stream. Re-reading a key always uses the same
bytes. Each rejection rule samples a uniform element of its target set,
and the unused suffix after the stopping time is independent of the
accepted draws. The two shuffles are uniform Fisher–Yates shuffles.
Conditional on all mother matrices, the tail output rows have precisely
the independent sampling law used in the entropy and collision bounds.
The head's slopes are independent across gates even when a page spans
two layers. The code is shared across interleaves.

One can sample all these independent streams privately before any
adaptive read. This gives an all-centers statement for a single random
setup. In particular one cannot restrict the list proof to the subset
of rows requested by a verifier, or condition it on a verifier's access
pattern. The same caution applies to conditioning on a short expansion.
We charge an explicit exceptional event for long expansions below.

The Low512 base and six-layer moment bounds give a setup failure of
at most $2^{-168}+2^{-147}$. With the three tail certificates the sum is

$$
p_{\rm set}=2^{-168}+2^{-147}+24\cdot 2^{-160}.
$$

Here the head zero bound is 37,702 and the strict list bound is 824.
At threshold 99,514 the pairwise count gives
$\lfloor 262144(99514-37702)/(99514^2-262144\cdot37702)\rfloor=823$.
The [weighted-support and three-line argument](../paper/soundness.tex)
therefore applies with $L=824$, or conservatively with $L=220000$.
No union over access patterns or repeated openings is needed for the
setup. The [finite checks](../certificates/heads.py) cover the numerical
code bounds. The distributional argument is a separate step.

The [indexed constructor](../src/engine/indexed.rs) hashes a descriptor
containing the setup version, field, hash, EAA and mixing parameters,
page and index formats, seed and draw counts. The [identifier updates](../src/engine.rs)
then bind all four gate thresholds, terminal sumcheck, the single
anchor and the 4/2/2 schedule, in that order. Neither the choice to
materialize rows nor the short transport changes this identifier.
The two paths use the same page and row functions. In layer length
$\ell$ the offset of slope $j$ in the flat head array is
$\ell-4096+j$. The sampler retains the accepted words of the first
read in order before taking any replacements from its continuation.

## Counting setup accesses

Each stream begins with the same full initialization block. The three
frames after it occupy $17+41+15=73$ bytes. They fit with padding into
one rate block, whose permutation output gives the first 168 bytes.
Further output blocks require one more permutation entry each.
The following counts assume no rejections and include only the bytes
requested by the sampler. The output-block column rounds up separately
for each stream.

| Source | Requested bytes | Output blocks |
|---|---:|---:|
| EAA and tail slopes | 912,112 | 5,430 |
| Head slope pages | 2,064,384 | 12,288 |
| Tail 1 rows, 360 bytes each | 11,796,480 | 98,304 |
| Tail 2 rows, 300 bytes each | 4,915,200 | 32,768 |
| Tail 3 rows, 260 bytes each | 2,129,920 | 16,384 |
| Total | 21,818,096 | 165,174 |

The common stream needs $24575+24576+4095+4096=57342$ accepted
64-bit words for EAA, plus $32736+16256+7680=56672$ for tail slopes.
The head needs $262144-4096=258048$ slopes. The tail mix needs
$32768\cdot36+16384\cdot30+8192\cdot26=1884160$ index-coefficient
pairs. The 16-bit indices require no rejections. The total number of
accepted 64-bit words is $A=2256222$. Counting the common initialization
once gives 165,175 permutation entries for a collision-free minimal
expansion with no rejection. This is a count of distinct permutation
entries, independent of memory layout. Copies, unused prefetches and
repeated evaluations have different machine costs.

A lean verification expands the common stream, visits at most six
head pages per head query and uses at most one mixed row per distinct
tail index. Recomputing the last row for authentication and for the
terminal equation uses the same stream. With no rejections the setup
part of the distinct-entry count for one cold verification is at most

$$
1+5430+6s_0+3s_1+2s_2+2s_3.
$$

This gives 6,164, 6,167 and 6,158 respectively in schedule order.
These figures exclude the commitment and opening transcripts. They
are upper bounds for a reader taking exactly the specified blocks.

Every conditional rejection probability is at most $2^{-32}$. In the
independent-stream experiment, 24 or more rejected words imply at
least 24 rejections within the first $A+23$ attempted words in a fixed
full expansion. A union bound gives

$$
p_{\rm long}\le\binom{A+23}{24}2^{-768}<2^{-240}.
$$

Each extra word increases the number of output blocks by at most one.
Outside this event, the full setup can be read with at most
$S=165175+23=165198$ distinct permutation entries. This cap is for
the proof only. A live reader must continue rejection sampling, even
on the last word of a page.

## Seven differences per distinct terminal leaf

Let $x_*$ be the disclosed length-64 vector. The three challenges
contracting the last eight rows are the seventh through ninth of the
nine switch challenges. Put $c=\chi(r_7,r_8,r_9)$. For the full leaf
$v\in\mathbb K^8$ at index $j$ define $d_i=v_i-v_0$ for $1\le i\le7$.
The decoder computes

$$
v_0=\langle D_3[j],x_*\rangle-\sum_{i=1}^7 c_i d_i,
\qquad v_i=v_0+d_i.
$$

Since $\sum_i c_i=1$, this is the unique full leaf with the supplied
differences and the prescribed contraction. It works even at Boolean
challenges and uses no inversion. Honest linear encoding guarantees
the equation, so every honestly compressed leaf expands to its
original bytes.

The [last-leaf codec](../src/protocol/last_leaf.rs) orders distinct
indices increasingly. It checks canonical extension elements and
appends the ordinary sibling digests. The [verifier](../src/protocol.rs)
authenticates width 192 and absorbs **exactly the consumed full
authentication bytes** under tag 10. If that consumes $u$ bytes for
$b$ distinct leaves, the physical proof advances by $u-24b$ bytes.
Any trailing quadratic replies copied into temporary storage remain
outside the hashed frame. The original 19 draws in order, with
multiplicities, still determine the linear batch. The saving is $24b$
bytes, at most 456 bytes and on average
$24\cdot8192(1-(8191/8192)^{19})\approx455.50$ bytes under uniform draws.

**Reduction.** Fix the setup, oracles and a run of the short verifier.
At the instant it reconstructs the full frame, use the ordinary
full-leaf verification relation on that frame within the same execution.
The same tree addresses, work inputs, prefix bytes and later challenges
are used. Every accepted short proof thus gives an accepting full
transcript for exactly the same commitment and evaluation. The converse
is only required for honest proofs. A malicious full proof need not
satisfy the decoder's extra equation at each sample.

This is an in-place implication between verification predicates. There
is no second external registration, new commitment or restarted oracle
log. Preserve the original first-use and freeze times. Charge any indexed
setup accesses needed for reconstruction at their actual times, including
on rejecting branches. The arithmetic itself makes no tree or challenge
queries. A hypothetical full verifier can use the same parameter access
order. This avoids assuming that a separate implementation reading rows
later has the same ordered log. A full and a short transport can share
the identifier for the same underlying protocol when a fixed outer
parser selects the format. The change from sequential to indexed
setup requires a distinct version. The reduction always compares two
verification relations at the **same** identifier.

## Work bound with on-demand reads

The full-stream proof uses 29 challenge prefixes for a complete
opening, including the anchor. Setup streams contain no roots or work
challenges. Let $N$ count only fresh relevant challenge streams. Then
$N\le P$ even when a privately completed setup is present, because its
domain differs from both transcript domains. The paper's online
simulator assigns unique paths to reachable capacities and identifies
each padded prefix and squeeze position. The same construction handles
all indexed keys. Extending the set of setup prefixes leaves $Q$ and
the local probability bounds unchanged.

The entry coefficient is independent of the old weight. A batch uses
27 recycled coefficients, one fresh $\omega$, and independent remaining
coefficients. All first three draw counts are at least 28. Changing 55
to 56 only adds one independent coefficient. Changing 79 to 78 removes
one. In the exceptional-point estimate one fixes the sample and all
fresh batch coins and quantifies over every possible reply, so the
affine dependence on the 27 seeds has the same rank bound. The three
initial potential bounds remain below $2.320\cdot10^{-14}$, $0.002109$
and $0.430185$. Including the endpoint, polynomial and crossing events
at the keys where they occur, the maximum ordinary-key cost satisfies
$K_*\beta<0.375000001$. This uses the [fold checks](../certificates/check.py).

For the four tables use $(T_i)=(99514,8192,1024,128)$ and
$(n_i)=(262144,32768,16384,8192)$. Set

$$
\begin{aligned}
 e_i&=((T_i-1)/n_i)^{s_i},\\
 \eta_i^*&=e_i+\mathbf 1_{i<3}(28/Q+32\cdot 2^{-129}),\\
 h_i&=\left\lfloor\frac{874H}{1000K_*\,\eta_i^*}\right\rfloor,\\
 \xi&=\max_i\eta_i^*,\qquad
 \alpha=\max_i h_i\eta_i^*/H,\qquad b_t=\xi(1+Ht)/C.
\end{aligned}
$$

These formulas give the integer thresholds above, $K_*\alpha\le0.874$
and $K_*b_{K_*}<3\cdot10^{-14}$ in all three cases. As in the paper,
a valid challenge, nonce and full digest authorize a single post-gate
key. Guessing unseen values and reuse of an earlier challenge are
charged to $b_t$. The tree and gate arguments give the same bounds
$\mathbb E[(\binom M2+M(N+U))/C]$ and
$\mathbb E[\alpha D+(\beta+b_t)N]$.

**Private completion.** For a lazy verifier, conceptually query the
entire setup first in both experiments, privately, stopping this
auxiliary computation at the cap $S$. In the real experiment reading
entries of the already sampled permutation without releasing them
cannot change the adversary's view. In the simulator these auxiliary
entries use only setup paths. They perform no registrations. Charge
actual accesses to the public experiment as if the private reads
had never happened. A public first access to a privately read entry
still counts. Keep the public ordered log separately and allow the
extractor to use the privately completed public matrices. In the coupled
run the same matrices can be obtained by replaying the setup against
the permutation. The proof pays for the extra accesses below. If the cap
is exceeded in the simulation, charge $p_{\rm long}$ without conditioning
the remaining events on its complement.

Let $R=t-D$, $x=R-M\ge P+U$ and $\zeta=(t+S-1)/(VC)$. At entry $i$
the coupling loss is at most $iV/(VC-i+1)$, now for at most $P+S$
entries. Since $P+S<V$, the same support comparison as in the paper
applies. Using $N+U\le x$ and $P\le x$, the expected tree and
permutation loss is bounded by the expectation of the left side below.

$$
\begin{aligned}
 \frac{\binom R2-\binom x2}{C}
 +\frac{(P+S)(P+S+1)}{2C(1-\zeta)}
 &\le R\,a_t+\Delta_t,\\
 a_t&=\frac{t+1}{2C(1-\zeta)},\qquad
 \Delta_t=\frac{2tS+S(S+1)}{2C(1-\zeta)}.
\end{aligned}
$$

The $S$ extra entries do not receive ordinary challenge charges. Combining
the estimates gives

$$
\Pr[\mathsf{Bad}]
\le p_{\rm set}+2^{-240}
 +t\max\{\alpha,\beta+b_t+a_t\}+\Delta_t .
$$

For $1\le t\le K_*$, replace $a_t,b_t,\zeta$ by their upper endpoints
and use $1/t\le1$ on the constant terms. With
$\zeta_*=(K_*+S-1)/(VC)$ the resulting scaled coefficient is at most

$$
K_*\left[
 p_{\rm set}+2^{-240}
 +\max\left\{\alpha,\frac{0.375000001}{K_*}+b_{K_*}+a_{K_*}\right\}
 +\frac{2S+S(S+1)}{2C(1-\zeta_*)}
\right]<0.875002 .
$$

For a short numerical check, $K_*p_{\rm set}<0.000001913$,
$K_*a_{K_*}<1/2+2^{-92}$ and the last fraction scaled by $K_*$
is below $2^{-93}$. If the public experiment already charges a full
setup expansion, the private completion and its extra terms can be
omitted.

## Scope of the review

The code certificates and the local lifting arguments remain mathematical
inputs to this reduction. The bound assumes that every reader agrees on
the same canonically indexed streams, including after a rejection or a
cache miss. A prover-supplied parameter cache cannot be trusted without
an independent check. A concrete fixed seed does not itself certify a
good code. The analysis gives no joint bound for selecting a seed,
schedule or format after seeing oracle answers. It makes no claim of
hiding, zero knowledge, post-quantum security, or concrete security of
SHA-256, SHA3-256 or TurboSHAKE128. The straight-line extractor uses
oracle logs available in the experiment. A standalone verifier need
not have access to those logs.
