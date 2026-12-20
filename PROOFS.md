# Proof guides

[Results and reproduction](README.md) · [中文证明](PROOFS.zh-CN.md) · [Related work](PRIOR_ART.md)

The descriptions below give the mathematical arguments and point to the detailed estimates in Lean. The names in brackets link to the relevant source.

## 1. The cost of requiring distinct side lengths

For [MO 519868](https://mathoverflow.net/q/519868), let $A(n)$ denote the minimum area of a convex lattice $n$-gon and $B(n)$ the minimum under the additional constraint of pairwise distinct Euclidean side lengths. Write $M$ for either function.

### Encode area by the edge vectors

[PolygonGap](Research/PolygonGap.lean#L28) uses a finite set of labels, a successor permutation and supporting half-planes. Every vertex lies on the left of every directed side, allowing equality. Each other side has an endpoint strictly on the left. This excludes counting a subdivided side twice. [Result](Research/Result.lean) proves injectivity of the vertices, that the permutation forms one cycle, and attainment of both minima for $n\ge3$. Attainment uses the half-integrality of area.

The question gives the following useful observation. Under the integral shear $(x,y)\mapsto(x+ky,y)$, each squared-length difference is a polynomial of degree at most two in $k$. It vanishes identically only for equal or opposite vectors. Equal directed edges are already excluded. If no opposite pair occurs, avoiding finitely many integer values of $k$ makes the lengths distinct while preserving area and integrality.

Let $D$ be the determinant and put $\sigma(v)=1$ for $v_2\ge0$ and $-1$ otherwise. Sorting by direction and using closure gives

$$
8\,\mathrm{area}=\sum_{i,j}\bigl(1+\sigma(e_i)\sigma(e_j)\bigr)|D(e_i,e_j)|.
$$

[Geometry](Research/Geometry.lean#L64) relates this expression to the shoelace formula and constructs polygons from admissible collections of vectors. The formula lets us control area when directions change order.

### Extend good templates to every large order

Fix a large integer $R\ge8$. Choose a sufficiently large $n$ and a template of area $x\le n^3$. In suitable integral coordinates the sums $X,Y$ of absolute horizontal and vertical edge components satisfy $0<Y\le X$ and $XY\le24x$ by [Width](Research/Width.lean).

The basic idea is to replace a typical edge by $\ell$ nearby edges whose sum approximates the original edge scaled by $(\ell^2,\ell)$ in the two coordinates. Area then scales by $\ell^3$. Doing this carelessly introduces repeated directions or exact opposite pairs. [Count](Research/Count.lean) puts at most $2n/R$ exceptional edges aside. [Primitive](Research/Primitive.lean) and [Clones](Research/Clones.lean) assign the other copies distinct directions using ranks among coprime integers. [Fresh](Research/Fresh.lean) and [Fill](Research/Fill.lean) supply unused directions and enforce exact closure with the last three edges. [Budget](Research/Budget.lean) bounds the area error.

Precisely, for every sufficiently large target size $N$, [spread](Research/Spread.lean#L50) supplies an integer $\ell>0$ such that

$$
(R-2)n\ell\le RN,\qquad M(N)\le\ell^3(x+480n^3/R).
$$

Put $a=\liminf M(n)/n^3$ and take a template with $x/n^3\le a+1/R$. The entire tail of $M(N)/N^3$ is bounded above by $(R/(R-2))^3(a+481/R)$. Letting $R$ grow proves [convergence](Research/Limits.lean#L68). Write $\alpha,\beta$ for the limits corresponding to $A,B$.

### Where the factor 16/15 comes from

Split the edge vectors of a distinct-length polygon of area $P$ into two groups. A vector with a shorter oppositely directed partner goes into the second group and is shortened to a nonzero lattice vector of at most half its length. The others form the first group. Each group now contains at most one vector per unoriented direction. For a group $S$ set $Z_S=\sum_{i,j\in S}|D(u_i,u_j)|$. The [difference-body](Research/PolygonGap.lean#L171) and [mixed-area](Research/PolygonGap.lean#L314) bounds give the [split inequality](Research/PolygonGap.lean#L512)

$$
(\sqrt{Z_S}+2\sqrt{Z_T})^2\le12P.
$$

Fix $0<a<\alpha$. For a large enough group of size $s$, adjoining the negatives produces a centrally symmetric $2s$-gon with area $Z_S/2$. Hence $Z_S\ge16as^3$. The same applies to the second group of size $t$. Discarding any group below the fixed size threshold costs only a bounded number of directions. For the retained sizes use

$$
5(s^{3/2}+2t^{3/2})^2\ge4(s+t)^3.
$$

Consequently $P\ge(16/15)a(s+t)^3$. Divide by $n^3$, take limits and then let $a$ increase to $\alpha$ to obtain [the gap](Research/PolygonGap.lean#L1461).

### Bound the ratio from above

For the ordinary lower bound split the nonaxial vectors by their vertical sign and pass to primitive representatives. In one half let $x_i$ be the slopes (horizontal divided by vertical), $b_i$ the absolute vertical coordinates, $W=\sum b_i$ and $E=\sum_{i,j}b_i b_j|x_i-x_j|$. [RowsBound](Research/RowsBound.lean) bounds the available directions per row by sieving primes through 47. [Polar](Research/Polar.lean), [Bridge](Research/Bridge.lean) and [Summation](Research/Summation.lean) add the row estimates over the level sets of $\sum_i b_i|x_i-s|$. For $N$ vectors in the half, [CubicBound](Research/CubicBound.lean) yields

$$
N^3\le\frac{27\cdot41}{3200}\pi^2 E+589824 WN+1.
$$

The width bound gives $Y=O(n^{3/2})$. Combining both halves in the area formula therefore leaves a lower-order error. At most four axial edges were omitted. [Lower](Research/Lower.lean) gives $\alpha\ge200/(1107\pi^2)$.

For the distinct-length upper bound a [table of 20 rows](Research/Table.lean) specifies heights $h$, widths $t$ and residues $a$. For $-mt\le j<mt$ take the pair $(2jh+a,h)$ and $(-(2jh+a+h),-h)$. [Strips](Research/Strips.lean) checks the directions. The offset prevents an exact opposite pair. Summing absolute determinants and adding three closing sides gives, for $m\ge8$,

$$
B(103520m+3)\le \left(\frac{98598014912408}{3}+\frac{20\cdot10^{24}}{m}\right)m^3.
$$

Since the full limit exists, this one subsequence gives the [upper bound](Research/Sharp.lean#L112) on $\beta$. Combining the bounds gives [the strict ratio bound](Research/Result.lean#L77) $\beta/\alpha<1.61843$.

## 2. A family of counterexamples for random leaf removal

In [MO 519876](https://mathoverflow.net/q/519876), $C_T(k)$ denotes here the probability that independent survivors on the same tree have distance **less** than $k$. A counterexample at $k=1$ suffices. The mechanism is that the random choice of the last arm distributes mass across many possible survivors. The common hub must be counted separately.

### The last arm

Take $m=u^4$ arms of $L=u^{12}$ edges, with $u\ge10$ an integer. Until only one arm remains, each live arm supplies exactly one leaf. [TreeCheck](Research/TreeCheck.lean) and [Uniform](Research/Uniform.lean) justify this rule and identify the remaining path. The [recurrence](Research/LeafRec.lean) averages over the live arms, decreasing one length by one. When one arm of length $r$ remains, the two path endpoints are equiprobable at every step. The survivor's position from the hub has mass $\binom rj 2^{-r}$ by [PathLaw](Research/PathLaw.lean).

Let $Z_{i,r}$ be the probability that arm $i$ is last with $r$ edges left. Introduce $p_j(t)=e^{-t}t^j/j!$ and $W_L(t)=1-\sum_{j<L}p_j(t)$. The analytic form of the recurrence is

$$
Z_{i,r}=\int_0^\infty p_{L-r}(t)\,d\bigl(W_L(t)^{m-1}\bigr).
$$

Intuitively each arm has a unit-rate clock. At the instant the other arms have all finished, the named arm has made exactly $L-r$ deletions. [Flow](Research/Flow.lean#L142) proves the identity from the finite recurrence by differentiation and induction. The formal object `Total` uses an antiderivative starting at zero and its limit at infinity.

### Bound every atom

The [Poisson estimates](Research/PoissonTail.lean) use the fourth central moment $t+3t^2$. Below $3L/4$ the integral contributes at most $1/(4u^9)$. Above it, the integrand is bounded by $3/(4u^9)+u^{-5}(1-W_L(t))$. The extra factor integrates to $1/m$ against $d(W_L^{m-1})$ on the full interval. Thus [each last-arm event](Research/LastArm.lean#L87) has probability at most $2/u^9$.

For fixed $j>0$, summing the path masses $\binom rj2^{-r}$ over $1\le r\le L$ gives at most 2, and for $j=0$ at most 1. Hence each noncentral vertex has mass at most $4/u^9$. Summing the central contributions over all arms **before squaring** gives hub mass at most $2/u^5$. The noncentral squared masses sum to at most their largest mass times their total mass. [SpiderLaw](Research/SpiderLaw.lean#L61) and the central binomial bound in [PathLaw](Research/PathLaw.lean#L85) give

$$
C_S(1)\le4/u^{10}+4/u^9<1/(2u^8)\le C_{P_n}(1),\qquad n=u^{16}+1.
$$

[Refutation](Research/Refutation.lean#L33) checks equal orders and at least three neighbors of the hub. Taking complements reverses the original tail inequality.

### Fixed distance thresholds

On the same arm, fewer than $2k$ positions lie within distance $k-1$ of a fixed position. On different arms both survivors must lie within $k-1$ of the hub. Using the pointwise bound on the labeled arm-position probabilities gives [the estimate](Research/Threshold.lean#L83)

$$
C_S(k)\le 8k/u^9+(4k/u^5)^2.
$$

Since $C_{P_n}(k)\ge C_{P_n}(1)$, the ratio is at most $16k/u+32k^2/u^2$. This is below one for $u\ge32k$ and [tends to zero](Research/DistanceLaw.lean#L43) for each fixed $k\ge1$.
