# An exact, non-Gaussian central limit for arbitrary interleaving

Let one known positive iid row have finite exhaustive deterministic binary tests and a finite total output relation. Assume that every minimum-mean exact tree starts with the same tag partition, up to reversing its two outcomes. After observing tag y, let a_y be the minimum further expected cost and assume it can be achieved by a tree of **constant cost a_y** on that residual. Other equally fast trees on the same residual may have positive variance. Let v_y be the largest possible variance among these mean-optimal conditional trees. Put

    A=1+E a_y,       V₀=Var(a_y),       V=E v_y,

and suppose V₀,V>0. For b_n=nA+c√n+o(√n), the optimal capped all-output success over *arbitrary interleaved algorithms and guesses* converges to

    Pr[√V₀ G₀−√V |G₁| ≤ c],

where G₀,G₁ are independent standard normals. The CDF describes the optimized probability separately at each cap. The policy that attains the upper envelope depends on c; the formula does not assign a negative mean fluctuation to the duration of one fixed strategy.

For identification on (5,2,1,1,1)/10 with every subset membership query, the sole optimal root partition is the heavy atom versus the rest: in both optimal depth-multisets the weight-5 atom alone has depth one. The two tag-child mean costs are 0 and 2, both attainable with constant duration. On the nontrivial child a three-level chain has conditional excesses −1,0,1 with probabilities 2/5,1/5,2/5, and a balanced tree has zero variance. These exhaust optimal shapes; in a four-leaf full binary tree the depth multisets are (2,2,2,2) and (1,2,3,3). Thus V₀=1 and V=2/5. At b=2n the optimal unrestricted success converges exactly to

    1/2+arctan(√(2/5))/π = 0.6795085…,

whereas every sublinear-width family has limiting optimum 0.5419601… at this budget. The earlier constant 0.5897543… was achieved by fixing a single post-tag strategy without switching when the deficit vanished. [Central-width converse](QUERY-CENTRAL-WIDTH.md) · [Sequential limiting curve](QUERY-CENTRAL-INTERLEAVING.md)

## A capped policy attaining the folded-normal bound

Read all tags and put D_n=nA+Σ(1+a_y−A)−b_n, the realized excess of the all-safe cost over the cap. If D_n≤0, use the constant-duration tree on each row. Otherwise run maximum-variance mean-optimal conditional trees, one row at a time, until their cumulative centered durations are ≤−D_n, at which point use constant-duration trees on every remaining row. Truncate and guess at the physical cap. The untruncated plan exactly finishes within that cap if the centered path ever reaches the indicated lower level. All raw costs are positive, so truncation preserves this implication.

Conditionally on the tag counts, choose all rows of the first tag, then all rows of the second. Before switching, the two runs are prefixes of independent iid centered walks, with bounded increments and final lengths given by the two counts. On every deterministic sequence of counts with frequencies tending to the tag probabilities, the invariance principle applied separately to each run gives a concatenation of independent Brownian paths with total terminal variance V on the √n scale. A zero-variance run is constant. The minimum of the concatenation has law −√V |G₁| by reflection. The tag fluctuation converges to √V₀ G₀, and the conditional convergence of the minimum along every such deterministic count sequence makes those two limiting variables independent. For instance one can first restrict the counts to an o(n) window containing them with probability tending to one, and use the sequential characterization of convergence to obtain uniform conditional convergence at each continuity point. The boundary of the displayed sum has probability zero. In the five-atom case the optional walk is a symmetric lazy unit walk and ordinary lattice reflection and the binomial CLT suffice.

## Every interleaved solver obeys the same upper

Use the positive least-atom posterior, physical completion, and finite regret pruning from the width note, without a width restriction. It suffices to study exact informative policies with at most B=⌈n^(2/3)⌉ positive-regret probes on each path. The discarded success probability tends to zero, and the budget shift from guesses is o(√n). If ξ=1+a(child)−a(parent)−δ is the bounded centered work increment at each test, then N=nA+M+Σδ with M=Σξ, and all δ≥0.

In each row, flag the first positive-regret test and mark it and all later tests of that row as exceptional. There are at most QB exceptional increments. Under the physical filtration, a test's exceptional status is known before revealing its answer, even for the first flagged test. Their full centered sum therefore has variance O(B). For a row whose very first test is exceptional, its tag fluctuation Z_i=1+a_{y_i}−A was never counted as a regular tag increment. The sum of Z_i over these exceptional first touches also has variance O(B). To check the latter point, expose whole raw rows to the analyst in first-touch order. The algorithm's choice of the next new coordinate and of its first test is determined by the previously exposed rows and the fixed tape. Each fresh row still has its original independent law. The predictable indicator of an exceptional first test then selects a centered bounded Z_i, and there are at most B such choices. The two variance estimates may use different filtrations; their difference is still o_p(√n) by the triangle inequality.

All regular first probes reveal the tag, with increment ξ=Z_i. All subsequent regular probes are on the corresponding tag residuals and have zero regret. Writing W for the sum of these subsequent regular increments, the preceding paragraph gives the uniform decomposition

    M=Σᵢ Z_i+W+o_p(√n).

In the *enlarged* filtration revealing every tag at the start, every increment counted in W still has conditional mean zero and the same conditional variance G as in its one-row residual. A row contributing to W already had its tag revealed by an optimal physical probe. Product rectangularity keeps every other hidden part of the unqueried rows conditionally independent given their tags and physical histories. Marked rows contribute zero thereafter, so their responses require no martingale property in this enlarged filtration.

Initialize the local maximum-variance remaining potential at v_y for each row and freeze it after the first exceptional probe of that row. Freeze it also while awaiting that row's first tag test, which costs no optional variance. For every regular subsequent probe, G+E[V_next | past]≤V_now by the zero-regret maximum recursion. The sum of realized changes minus their conditional expectations is a martingale of bounded increments over at most Qn steps. Consequently the predictable quadratic variation of W obeys

    ⟨W⟩ ≤ Σᵢ v_{y_i} + R_n,       E[R_n² | all tags] ≤ Cn.

Indeed the telescoped final potentials are nonnegative. Conditional on the tags, exceeding the displayed initial variance by εn has probability O(1/(ε²n)), uniformly over algorithms. Tag frequencies give Σv_{y_i}/n→V in probability.

For completeness a bounded-increment martingale with this variance budget has the following sharp one-sided crossing bound. Conditional on tags with Σv_{y_i}/n≤V+ε, start at normalized distance x>0 from zero. For t>0 put H(t,x)=2Φ(−x/√t); this is nonnegative, at least one for x≤0, and H_t=H_xx/2 on the entire real line. Start with t=V+4ε and, before each increment, decrement t by the known conditional variance of that increment divided by n. Stop at a crossing, at the end, or just before the variance clock would exceed V+2ε. Then t≥2ε and the uniform bounded-derivative Taylor estimate shows the conditional expected increment of H is O_ε(n^(−3/2)); the variance term cancels the time derivative. Over at most Qn probes the cumulative error is o(1). Since the stopped value bounds the crossing indicator, the crossing probability is at most 2Φ(−x/√(V+4ε))+o(1), plus O(1/(ε²n)) for the excluded variance-clock event. Constants are uniform in the starting margin x and the tags satisfying their variance bound.

Finally absorb the o_p(√n) remainder and the budget rounding into an arbitrarily small fixed margin η. If the compulsory normalized deficit (ΣZ_i)/√n−c−η is positive, M≤b_n−nA+o(√n) requires that W reach the negative of that deficit in normalized units. For a nonpositive deficit use the trivial bound one. Integrate the crossing bound over the tag law, then let ε,η↓0. The resulting upper is the lower policy's folded-normal formula. All steps are uniform in the original deterministic policy and hence also cover private lotteries.

The sharp crossing argument is the usual Gaussian heat-kernel test on a predictable variance clock. The additional points are the reduction from actual guessing, the decomposition on exceptional first touches without conditioning their tags, and the variance accounting for arbitrary interleaved residual tests. The full limiting comparison is presently a paper theorem.

The tagged upper, its first-touch and conditional-variance steps, and the matching switching policy passed independent mathematical review. A general variance-clock argument now bounds all finite models and recovers this entire tagged upper immediately. The five-symbol root and child first/second moments, mandatory optimal root and witnessing physical trees are checked in Lean. [Nonauthor audit](TAGGED-GAUSSIAN-REVIEW.md) · [Universal bound](QUERY-UNIVERSAL-GAUSSIAN-BOUNDS.md) · [One-row physical certificate](../proofs/QueryTaggedCritical.lean) · [Exact finite numerical replay](../checks/check_critical_interleaving.py)
