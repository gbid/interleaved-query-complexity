# The reverse inequality from expanding physical price grids

Fix a positive law on a finite row with a finite solvable output relation and exhaustive unit-cost binary probes. At one informative history U let E(U) be the work/entropy epigraph of feasible conditional responses, extended downward in work and upward in entropy. At a certified residual it is {w≤0, c≥0}. At an unresolved residual it is the intersection over first actions a of their forced-action epigraphs. These intersections use separate copies of the subsequent history for each first action. The cone program on a shared history graph can impose additional compatibility constraints when transitions merge.

The physical finite-grid theorem yields a capped decoder for each mesh and grid size. A direct expanding-grid argument proves that the continuous one-row program gives precisely its unrestricted error exponent at 0≤t<D. It avoids construction or differentiation of an infinite-horizon price Bellman equation. The proof also gives a qualitative convergence result for approximate dynamic programming on the one-row graph. [Finite physical price scheduler](../proofs/QueryBatchDecoder.lean) · [Converse via the entropy-program infimum](../proofs/QueryEntropyInterior.lean) · [Independent optimization-geometry audit](ENTROPY-GEOMETRY-REVIEW.md)

## Local geometry

The forced-action epigraph consists of (w,c) with a binary response q and child feasible pairs (w_b,c_b) satisfying

    w ≤ 1 + Σ_b q_b w_b,      c ≥ Σ_b q_b(log(q_b/p_b)+c_b).

Every such epigraph is convex by mixing the reach-scaled flow witnesses. Its closure follows by choosing canonical conditional responses: on each history choose the response to every action, then take the least guaranteed work and greatest entropy over actions bottom up. Binary simplices and their finite products are compact. The term q log q is continuous at zero. Thus feasible pairs are precisely the compact set of canonical guarantees plus the closed slack quadrant {w≤0,c≥0}. This also gives attainment of every price support ψ_U(s)=max(w s−c) at s≥0.

A closed convex epigraph containing both slack axes and having nonnegative costs admits strict separation from any exterior point by a finite nonnegative price. To see the endpoint detail, take any strictly separating functional αw+βc. The slack axes force α≥0 and β≤0. Perturb β down by a sufficiently small positive amount: feasible costs are nonnegative, so the common upper bound persists and the exterior point keeps its strict excess. Now divide by the strictly positive negative cost coefficient. This handles points beyond the maximum feasible work as well as equality at that endpoint. Lean verifies the separation on arbitrary such sets. [Finite-price separation](../proofs/QueryEntropySeparation.lean)

At price s≥0 take child maximizers for ψ and choose q by Gibbs tilting. Their combined work/entropy pair belongs to the forced-action epigraph and has support value

    G_a(s) = s + log Σ_b p_b exp ψ_{Uab}(s).

The ordinary Gibbs inequality gives the reverse support bound. For the grid-to-entropy operational reverse only this attaining direction is needed.

## Supporting lines of the grids

Use grid number m with mesh 1/m and m² intervals, and write s_m=⌊ms⌋/m for a fixed s≥0. The grid root is the largest discrete convex sequence below its finite forced-action obstacles. At each residual V, its values obey 0≤v_m(j)≤|V| j/m, by induction over strict residual splits. At any j<m² it has a supporting line whose slope is nonnegative. One may use the forward difference since the grid increments are nondecreasing. At price zero the zero line also works.

For fixed U and s, take a line w_m x−c_m touching v_m at s_m. For large m one has m>2s, and evaluation at 0 and m gives

    0≤w_m≤2|U|,      0≤c_m≤2|U|s.

Compactness therefore permits a single subsequence of both coefficients whenever the sampled values exceed a proposed upper bound infinitely often.

Induct on |U| to show limsup v_m(⌊ms⌋)≤ψ_U(s) simultaneously for every fixed s≥0. Certified residuals have zero profile. Along a subsequence violating the bound, extract a convergent subsequence of the supporting lines, with limit w x−c. For every fixed x≥0 and every first action a the lines at x_m lie below that action's forced grid obstacle. By the child induction hypothesis, positivity of the probabilities and continuity and monotonicity of log-sum-exp,

    w x−c ≤ G_a(x).

Since G_a(x) is attained in the closed convex forced-action epigraph, finite-price separation puts (w,c) in that epigraph. This works for every first action using the same limiting line, and hence (w,c)∈E(U). Its value w s−c at the original target price cannot exceed ψ_U(s), contradicting the selected subsequence. Only the canonical rounded sequence is required for each fixed x; simultaneous convergence along every moving price is unnecessary. The elementary finite-grid shape and compact recovery already pass Lean. [Raw profile bounds](../proofs/QueryGridGeometry.lean) · [Bounded supporting lines](../proofs/QueryGridLines.lean) · [Compact recovery](../proofs/QueryGridCompact.lean)

For the opposite inequality in these grid support values, the vector of samples ψ_U(j/m) is discretely convex. The forced-action support identity puts it below each forced finite-grid obstacle once child grid supports dominate the child samples. Maximality of the discrete convex minorant and induction therefore give v_m(j)≥ψ_U(j/m) at every grid point. A bounded-work canonical representation makes ψ_U Lipschitz on the nonnegative price axis, so the sampled profiles converge at each finite price.

For each fixed grid the finite physical capped decoder, repeated for larger numbers n of rows at budget ⌊tn⌋, shows R(t)≥s_m t−v_m(⌊ms⌋). Passing to large m gives R(t)≥s t−ψ_root(s) for each s≥0. Finite-price separation again implies (t,R(t))∈E(root). Thus R(t) is at least the primal infimum under the weak work constraint. The physical entropy converse establishes the reverse bound at interior feasible work. This last use of separation does not assume differentiability, strict feasibility of all individual branches, or an attained finite maximizing root price.


## Verified scope

The end-to-end theorem begins with a finite query model and constructs a finite extensive-form game G in which each unresolved history offers all informative tests. Its variables are the root-reach-normalized flow, work and entropy triples in EntropyTree.Flow. For 0≤t<depth(G), Lean proves equality of the optimal physical failure exponent, the infimum of this program, and the price supremum. The root flow at its infimum exists. The remaining geometric facts are derived in the code: the canonical conditional guarantees form a compact set, their slack epigraph is closed, reach-weighted mixing gives convexity even when a branch has zero reach, and optimizing the fixed-action support gives the exact log-sum-exp. The price support is the supremum of affine minorants of the literal first-action obstacles. The separate nonnegative-price duality theorem also holds at any feasible boundary work. At exact deterministic depth the capped decoder can finish on every word; that physical exponent is outside the interior formula. [End-to-end equality and boundary dual](../proofs/QueryEntropyProgram.lean) · [Physically branching unfolding](../proofs/QueryEntropyUnfold.lean) · [Raw closure and compactness](../proofs/QueryEntropyRaw.lean) · [Local price-hull identity](../proofs/QueryEntropyDual.lean) · [Exact depth feasibility](../proofs/QueryEntropyDepth.lean)

The previous potential converse accepted padded certified histories as input. The new proof constructs the transitions, pads certified and no-information probes, and encloses all reachable records in a finite set using strict cardinality decrease of each nonidentity transition. Grid convergence and the finite bounded-round scheduler together yield a physical, all-input depth-capped tree with failure at most exp(−κn) and no more than |X|−1 adaptive parallel rounds for every κ below the primal value and all sufficiently large n. The numerical bit-complexity theorem is presently a mathematical proof. [Raw dispatch](../proofs/QueryEntropyDispatch.lean) · [Physical entropy lower bound](../proofs/QueryEntropyRawRate.lean) · [Expansion limit](../proofs/QueryEntropyGridConvergence.lean) · [Capped bounded-round attainment](../proofs/QueryEntropyRounds.lean)

The minimizing worst-case depth of an exact physical one-row tree equals the game depth used in the theorem. The Lean proof constructs an attaining tree and proves the matching lower bound for arbitrary exact trees, including trees with redundant probes. [Physical depth endpoints](../proofs/QueryEntropyPhysicalDepth.lean)
