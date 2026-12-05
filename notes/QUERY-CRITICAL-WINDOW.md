# The sequential regime near the mean and the square-root transition

Fix the known positive finite iid query model. Write D for minimum worst-case one-row exact depth and A for minimum expected one-row exact cost. Prune redundant probes and stop when the output certifies. The finite family of remaining one-row trees has bounded costs. Suppose A<D. Among trees attaining A let σ² be the smallest variance of their depth. This is positive, since a constant-cost tree of mean A would witness D≤A.

**Sequential optimality on an interval.** There is δ>0 and a fixed one-row exact tree T such that for every A≤t≤A+δ, independent sequential repetition of T attains the fully interleaved optimal known-iid error exponent. T has mean A and variance σ². In particular exponential interleaving gains on the five-bit example occur at budgets separated from the mean. This strengthens the leading Taylor coefficient to exact equality of the rate functions on a one-sided interval.

**Moderate deviations with arbitrary interleaving.** Let b_n be integer budgets with x_n=(b_n−nA)/√n tending to infinity and x_n=o(√n). For actual all-output error, allowing arbitrary early guesses and private coins,

    lim [−log e(n,b_n)]/x_n² = 1/(2σ²).

At any bounded nonnegative x_n the optimal error is bounded away from zero. The same holds for bounded negative x_n by monotonicity. The positive central error bound at x_n=0 distinguishes the operational limit from the fixed-budget exponent I(A)=0, which on its own permits subexponential decay to zero.

## Local coincidence of the price profiles

For each residual S use its conditional nominal law and corresponding A_S,D_S. Let Φ_S(s) be the optimized log moment of the completion depth of one exact one-row tree. Let Ψ_S(s) be the fully interleaved convex-minorant recursion, defined as the convex minorant of the minimum over informative tests of s+log Σ_b p_b exp Ψ_child(s). At a terminal both are zero. Induction gives Ψ_S(s)≥A_S s for every s≥0 by Jensen and the ordinary optimal expected-cost recursion. Always Ψ_S≤Φ_S by the moment recursion.

We show by induction that Ψ_S=Φ_S on a right neighborhood of zero, with strict Ψ_S(s)>A_S s for every s>0 whenever A_S<D_S. If A_S=D_S a worst-depth optimal tree has all leaf depths exactly A_S, since it has mean at least A_S under a positive law. The two profiles then coincide everywhere with A_S s.

Let A_S<D_S. By induction the pre-minorant obstacle F equals Φ_S near zero, as all strict children coincide there. A finite set of bounded integer-depth distributions has moment functions polynomial in exp(s). Their differences are either identical or have only finitely many positive roots. Thus on a sufficiently small right neighborhood one actual tree gives Φ_S, and its mean is A_S and its variance the smallest among trees of that mean, by differentiation. This variance is positive, and this one analytic log moment is strictly convex there.

Moreover F(s)>A_S s for every s>0. Equality for a minimizing action in the Jensen bound above would require 1+Σp_b A_child=A_S, all A_child equal, and Ψ_child(s)=s A_child on every branch. The induction hypothesis forces D_child=A_child for all these branches; the action and worst-depth optimal child trees would give D_S≤A_S. This contradicts the present case. Also F(s)≥D_S s−C_S for a finite constant C_S by the positive deepest branches and the recursive affine lower bound for child envelopes. Hence for each small fixed ε>0, inf_{s≥ε} F(s)/s>A_S by continuity, strict separation on compact intervals and D_S>A_S at infinity. Tangents to Φ_S at sufficiently small prices have slope below this infimum and intercept at most zero. They lie below F on [ε,∞), and on [0,ε] by local convexity. Consequently the global minorant equals Φ_S throughout a right neighborhood of zero. Beyond that neighborhood its convexity preserves strict separation from A_S s. This closes the induction.

At the root, positive variance implies the analytic derivative of the common local log moment maps that neighborhood onto a one-sided interval above A. Its tangent gives the global supremum of st−Ψ(s) there. The same price gives the Cramér transform of T, which is achieved by sequential repetition. In particular the rate is analytic near A from the right and

    I(A+v)=v²/(2σ²)+O(v³),       I′(A+v)=v/σ²+O(v²).

Here zero-cost event ties at the exact cap have no effect on a fixed positive interior deviation; the one-row budget is strictly below the worst depth of T on this interval. [General entropy formula](QUERY-ENTROPY-PROGRAM.md) · [Exponential moment and its global failure](QUERY-RISK-SENSITIVE-COMPARISON.md)

## A finite bound uniform in the critical range

For all sufficiently small 0≤t−A and large n the finite-estimate proof gives the sharper

    n I(t) ≤ −log e(n,b) ≤ n I(t)+C[1+√n(t−A)],      t=b/n.

To see this take u=t+4(Q+1)√(b+1)/n in the stopped change of measure. Root entropy K_root=I(u)=O((u−A)²). Every possible chosen action has KL(q||p)≤K_root and expected nonnegative remaining entropy ≤K_root. For binary responses, Pinsker gives |q_b−p_b|≤√(K_root/2). Since p_b≥π on each informative branch, every q_b is at least π/2 for small u−A. It follows at every child that K_child≤(2/π)K_root. Repeat down at most Q informative edges. Uniformly over all one-row histories and all allowed actions, K_h=O((u−A)²) and |log(q_b/p_b)|=O(u−A). For certified or forced probes use the nominal response and frozen potentials as before. The bound also holds when some u-dependent root optimizer is chosen arbitrarily among ties. The constants depend only on the fixed finite row model.

The entropy-compensated increments in the stopped proof now have conditional second moment O((u−A)²). The actual log likelihood on the high-tilted-probability joint event thus costs at most n I(u)+O(√n (u−A)). The work estimate and the π factor translating uncertified nominal transcripts to wrong outputs are unchanged. By the local derivative estimate n(I(u)−I(t))=O(1+√n(t−A)). This proves the claimed finite bound, exact moderate-deviation coefficient and critical positive-error statement. [Uniform interior argument and two-martingale proof](QUERY-FINITE-RELIABILITY.md)

For a fixed one-row tree the coefficient comes from the classical moderate-deviation expansion for bounded iid sums. The extra assertion is its optimality for all adaptive interleavings and actual all-output error, even with multiple mean-optimal local trees of different variances. The memoryless channel-coding literature similarly links a moderate-deviation exponent to dispersion, under a fixed channel and a message-transmission objective. [Altuğ and Wagner](https://arxiv.org/abs/1208.1924)
