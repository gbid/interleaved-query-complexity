# Every positive linear width gives a strict central advantage in the tagged models

Take a mandatory-tag model with a constant-duration mean-optimal continuation at every tag, and let 0<l<h be the extreme mean-optimal root standard deviations. Write p for the probability that the mandatory tag leaves an unresolved row. The tagged and width theorems identify two limits at centered budget c. For sublinear width the limit is F(c), the serial controlled-variance CDF. Without any width restriction the limit is G(c), the CDF of lZ−k|Z′| for k=√(h²−l²), where Z,Z′ are independent standard normals. A row is open once touched and until its output is certified. [Tagged hypotheses and completion policy](QUERY-TAGGED-GAUSSIAN.md) · [Sublinear-width theorem](QUERY-CENTRAL-WIDTH.md)

For a hard width cap w_n and b_n=nA+c√n+o(√n), the following comparisons hold at every finite c.

- Whenever liminf w_n/n>0, the limiting inferior optimal success is strictly above F(c). Thus any positive linear fraction already gives a strict gain in each of the two tagged examples.
- Whenever liminf w_n/n≥p, the optimal success converges to G(c). In both five-symbol identification and the five-fair-bit Boolean multiplexer, p=1/2. A width of ⌊n/2⌋ suffices for the unrestricted Gaussian curve.
- If liminf w_n/n=0 and w_n≥1, the liminf success is exactly F(c) by restricting to a sublinear subsequence and by serial feasibility.

The strict width-scale implication now holds in every finite model with A<D as soon as unrestricted success improves over serial at even one centered budget. The saturation at width p uses the tagged hypotheses. A subsequent general theorem computes every fixed-width curve and characterizes its approach to the serial endpoint. [General width surface](QUERY-WIDTH-FRONTIER.md) [General propagation theorem and finite-path bound](QUERY-WIDTH-PROPAGATION.md)

These statements do not identify the optimum for fractions strictly between zero and p.

## Strict comparison of the two CDFs

Conditioning a centered bivariate Gaussian on the sign of its second component gives the density g(x)=2φ(x/h)Φ(−kx/(lh))/h. For x≤0 the ratio to the serial density is (1+l/h)Φ(−kx/(lh)). This decreases strictly from 1+l/h>1 to (1+l/h)/2<1. For x≥0 the ratio is (1+l/h)exp(s²/2)Φ(−s), with s=kx/(lh). The factor exp(s²/2)Φ(−s) is strictly decreasing on s≥0, as seen by writing it as the integral from zero to infinity of exp(−u²/2−su)/√(2π). Thus the density difference changes sign exactly once from positive to negative. Since both total masses are one, G(x)>F(x) at every finite x.

## A tagged final block

Take 0<α<min(1,liminf w_n/n), and m=⌊αn⌋. Run the sign-feedback serial policy on the first n−m rows with the total centered target c_n=(b_n−nA)/√n. Temporarily allow exact completion beyond a budget and truncate the combined algorithm at b_n in its physical implementation. The sign of the running centered margin selects an available tree of variance l² or h². After the first n−m copies put X_n=c_n−ΣY_i/√n where Y_i are their centered costs. The remaining block has centered budget X_n√(n/m) in its own units. By the serial PDE strip estimate, uniformly in the initial c_n→c,

    E F(X_n√(n/m)) = F(c)+o(1).

Indeed the Taylor calculation runs only at remaining times t≥m/n bounded away from zero, where its cumulative discretization error is O_α(n⁻¹ᐟ²). No digital smoothing or weak convergence of the serial feedback trajectory is needed. The conditional centered increments have variance at most h², hence a fixed compact interval contains X_n√(n/m) with probability at least 1/2 for all sufficiently large n.

Now run the tag-first adaptive policy on the last m fresh rows. Its completion guarantee converges to G(x) uniformly on bounded intervals of the centered budget x, by monotonicity of the hitting event in x and continuity of G. The same convergence holds uniformly over the entire line by the same CDF argument, since the hitting-event probability is a distribution function with the indicated limits at both tails. For a common realization, the completed tag-first cost certificate is the all-safe cost minus the maximum cumulative saving obtainable along the full risky sequence; this makes the monotonicity explicit. The positive minimum of G−F on the chosen compact interval gives a strictly positive gain over F(c), after accounting for the o(1) uniform approximation. At most m rows need be open, and the preceding serial phase uses only width one.

## Enforcing width pn+o(n)

Scan tags of fresh rows in the prescribed order. Before reading a new tag with w_n unresolved rows held, finish one held row with its constant-duration safe tree to free a slot. With H the total count of unresolved tags, the number of such early safe completions is at most (H−w_n+1)₊: a forced completion occurs only once w_n distinct unresolved tags have already appeared, and each later forced completion needs another newly opened unresolved row. Under the product law H/n→p, so the count is o_p(n) whenever liminf w_n/n≥p. The decision about which row to remove uses only the tags and a fixed tie-breaking order.

After all tags, the all-safe budget relative to the deadline is unchanged, since each early completion used precisely its safe cost. The remaining rows can still be evaluated with the variance-maximizing continuations until the deficit is recovered. Conditionally on the tags, their bounded independent centered cost differences have exactly the distributions in the unrestricted argument, with at most o_p(n) of them omitted. One may couple with the unrestricted full risky sequence in the original order by supplying the omitted independent differences for analysis. The difference of their maxima of partial sums divided by √n tends to zero in probability: conditional Doob's inequality bounds the squared scale of the maximum omitted prefix sum by four times a constant times the number omitted. Its expectation divided by n tends to zero since the count/n is bounded and tends to zero in probability. Grouping by tags or retaining the row order both preserve this bound, provided the same order is used in the two coupled walks. The unchanged central hitting limit has a continuous CDF G. This proves attainment with the stated width. [Fair Boolean model](QUERY-FAIR-CENTRAL.md)


Foundations independently checked the strict Gaussian comparison, uniform suffix argument, exact width accounting and conditional maximal inequality. [Independent referee report](LINEAR-WIDTH-REVIEW.md)
