# A lower bound for ordinary Merkle multiproofs

Fix $n=2^h$ leaves, $s\ge1$ independent uniform draws with replacement,
and a rooted tree fixed before the draws. Each unopened child of an
opened node costs one digest. A queried leaf is sent once, at a fixed
width. The receiver knows the indices. Assume no cached digests or other
side information. Under these conditions a perfect binary tree minimizes
the expected number of transmitted digests over all tree shapes and
arities.

## Proof

Call a vertex active when its subtree contains a queried leaf. Let $D$ be
the number of distinct queried leaves and $M$ the number of transmitted
digests. Subtract the edges between active vertices from all child slots
of active internal vertices. If $d_v$ is the arity and $w_v$ the number
of descendant leaves, then

$$
M=1-D+\sum_{v\text{ active internal}}(d_v-1),\qquad
\mathbb E M=1-\mathbb E D+\sum_{v\text{ internal}}(d_v-1) f(w_v),
\qquad f(x)=1-(1-x/n)^s.
$$

Refining a node of arity $d$ into $d-1$ binary nodes leaves at most
$d-1$ active binary nodes if the original node was active, and none
otherwise. Unary nodes contribute nothing. Hence it suffices to consider
full binary trees.

Order the $n-1$ internal weights increasingly. For any $0\le k<n$ the
first $k$ vertices are closed under internal descendants, since weights
strictly decrease down each edge. With all leaves they form a forest of
$r=n-k$ trees, allowing isolated leaves. Their weight sum equals the sum
of the leaf depths $\ell_i$ in this forest. Set
$a=\lfloor\log_2(n/r)\rfloor$. The integer inequality
$\ell\ge a+2-2^{a+1-\ell}$ is tight at $a,a+1$.
Since $\sum_i2^{-\ell_i}=r$ by the Kraft equality in each tree,

$$
\sum_{j=1}^k w_{(j)}=\sum_i\ell_i\ge n(a+2)-r2^{a+1}.
$$

Taking the bottom $k$ internal vertices of a perfect binary tree gives
depths in $\{a,a+1\}$ and attains equality for every $k$. It therefore
minimizes every sum of the form

$$
\sum_j\min(w_{(j)},u)=
\min_{0\le k<n}\left(\sum_{j=1}^k w_{(j)}+(n-1-k)u\right).
$$

The increments of $f$ on the integers are nonnegative and nonincreasing.
Thus $f$ is a nonnegative linear combination of $\min(x,u)$ for
$u=1,\ldots,n$, with coefficients given by successive drops in those
increments, including a final drop to zero. This proves the claim.

## Scope and the final table

A fixed relabeling preserves the distribution. Opening a whole group
whenever one member is sampled also cannot help if each member costs
at least one digest. Refine the group into a binary subtree and replace
each maximal unqueried part by one digest. This never increases bytes.
The argument covers the expected cost of ordinary multiproofs. It does
not order their tail probabilities or cover selection among several
successful work nonces.

The short format uses another linear equation. The disclosed terminal
vector determines the folded value $z$ of a sampled column. Send
$d_i=v_i-v_0$ for $1\le i\le 7$. The eight folding coefficients sum to
one, so $v_0=z-\sum_{i=1}^7 c_i d_i$ without division. Restore all eight
values before hashing the column and absorbing the full frame. The width
falls from 192 to 168 bytes per distinct final leaf. The digest count stays
fixed. See the [reduction](indexed-security.md) for the exact scope.

## Exact byte counts

For a perfect tree let $G_{h,k}(x)$ count $k$-subsets of the leaves by
the number of sibling digests. Set $G_{0,1}=1$. Of the $r$ occupied
parents at the bottom, $k-r$ have two selected children. The remaining
$2r-k$ each contribute one digest and one binary choice. Consequently

$$
G_{h,k}(x)=\sum_{r=\lceil k/2\rceil}^{\min(k,2^{h-1})}
\binom{r}{k-r}(2x)^{2r-k}G_{h-1,r}(x).
$$

For $s$ draws and a transmitted leaf width of $b$ bytes the generating
polynomial of byte counts is

$$
\frac{1}{2^{hs}}\sum_{k=1}^{\min(s,2^h)}
k!\,S(s,k)\,x^{bk}G_{h,k}(x^{32}),
$$

where $S(s,k)$ is a Stirling number of the second kind. The product
$k!S(s,k)$ counts surjections onto the chosen leaves. Multiply the four
polynomials and shift by 4,072 fixed bytes.
The [compact wire checker](../certificates/compact_wire.py) computes the
strict upper tail beyond 98,304 bytes with integer arithmetic. Run
`python -B certificates/compact_wire.py --pmf 79 55 28 19` for a full
histogram. Each output probability is the reported count divided by two
raised to the reported denominator exponent.
