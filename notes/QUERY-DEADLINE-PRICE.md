# A price saddle for general finite query deadlines

On a finite promise X, take finitely many exhaustive unit-cost tests and a finite total relation. A row is certified when some output is valid on every compatible promised input. Let D be minimum worst-case exact depth, and let T range over exact nonrepeating decision trees. These may have depth greater than D. For a law p let C_p(k) be the smallest probability of remaining uncertified after k probes, optimized separately at each k. A capped partial policy extends to an exact tree, and the unconditional optimization defining C can thus use those same trees. Let H_p have survival sequence C_p(k). Define, for s≥0,

    I(p,s) = E exp(s H_p) = 1 + (exp s−1) Σ_{0≤k<D} exp(sk) C_p(k),
    A(p,s) = min_T E_p exp(s depth_T).

For 0≤t<D let B_p(t) denote the limiting root of optimal physical all-output Bayes error at budget floor(nt) under pⁿ. Let B_w denote the corresponding worst-word minimax base. Then

    inf_s exp(−st) max_p I(p,s) ≤ sup_p B_p(t)
           ≤ B_w(t) ≤ inf_s exp(−st) max_p A(p,s).

The two outer games differ only in whether a one-row tree can be selected separately for each deadline. When they agree, the full-simplex exchange follows at t. In particular this holds if each p admits a tree attaining all its one-row deadline values simultaneously. The optimizing trees may vary with p. The same inequalities compare separate and common iid risks on a compact convex family of strictly positive laws, or on one containing a strictly positive law and allowing convex smoothing within the family.

For the lower bound first take a full-support p. The certification convolution bounds physical error below by its least atom times the overflow tail for n iid copies of H_p. The elementary finite-type tail exponent is inf_s E exp(s(H_p−t)). This includes t below the mean and t equal to it because H_p reaches D with positive mass and t<D. For arbitrary p, mix in a fixed positive p₀ with weight δ. Concavity of the finite minima C_p(k) gives I((1−δ)p+δp₀,s)≥(1−δ)I(p,s) simultaneously in s. Now let δ decrease after taking the n-limit.

Sion applies to the centered moment itself. It is concave continuous in p by the tail sum, and convex continuous in s by the probability representation as a mixture of exponentials. On [0,K] the usual compact saddle holds. Since the contribution from p₀ tends to infinity as s tends to infinity, a finite K₀ contains all minimizing prices for K≥K₀. Extract a convergent subsequence of maximizing priors in the compact simplex. For each fixed finite s it achieves at least the common game value at s by continuity, giving the unbounded saddle. For the upper bound apply bilinear minimax at each price to the finite tree lottery against the allowed p. Independent common lotteries on n rows multiply the priced moments, even on a deterministic word for the full simplex. Stop at the cap and apply Markov. [Deadline product](QUERY-DEADLINE-CONVOLUTION.md)

## A three-duration example with conflicting worst deadlines

The eight raw symbols are numbered 0 through 7. A probe of one of the masks 10,29,59,94 returns its bit at the raw index. The output labels are 1,1,1,2,0,0,2,1. Under p uniform on S={0,2,3}, the best number certified on S after k=0,1,2,3,4 probes is respectively 0,0,1,2,3. Compatible leaves must certify against the entire eight-symbol promise even when evaluating these masses. Thus the ideal completion duration is uniform on {2,3,4}. A prior maximizes the two-probe survival with value one iff supported on {4,5,6}. There is a tree that certifies all three of those rows by probe three, whereas p leaves one third uncertified. No prior simultaneously maximizes both deadlines.

A physical lottery of denominator 18 consists of the following depth vectors, with the integer multiplicity first.

    1  33244333
    3  43233433
    3  43324333
    3  23433343
    3  24343333
    2  34243333
    1  33424333
    2  32423444

Write q_j for the probability of depth j on an arbitrary fixed raw input. Direct enumeration gives q₄≤1/3 and 6q₄−q₂≤5/3. For z≥6 the exact excess of its moment over the ideal moment is z²(z−1)[z(q₄−1/3)+(1/3−q₂)]≤0. Under a small fixed uniform contamination of p, the ideal CDF lower gives a failure base arbitrarily close to that for the uniform durations; the preceding common lottery attains its Chernoff upper. Thus for every 164/43≤t<4 both full-simplex bases equal

    min_{z≥1} (z²+z³+z⁴)/(3 zᵗ).

The unconstrained minimum lies at z≥6 since the tilted mean at six is 164/43 and tilted variance is positive. The singular prior alone has a smaller promise if used as a known Bayes source, so only the smoothed priors yield the stated physical lower. The general exchange for arbitrary rates and problems remains open.

## Priority

Drucker's direct-product paper supplies the adaptive product-of-fortunes method. The above lower specializes its philosophy using one-copy *deadline distributions*. Sundaresan analyzes moments of guesses for a whole source word under uncertainty; a guess of an entire word has a different cost from summing elementary probes of its coordinates. Controlled sensing tests one persistent global hypothesis. Compound channel studies communicate messages with an unknown fixed channel. None of these comparisons supplies the upper/lower equality between independently optimized Bayes exponents and worst-word physical query risk. [Drucker](https://arxiv.org/abs/1005.0644) · [Sundaresan](https://arxiv.org/abs/cs/0603064) · [Nitinawarat, Atia and Veeravalli](https://arxiv.org/abs/1205.0858) · [Shrader and Permuter](https://arxiv.org/abs/0711.0705) · [Mahajan and Tatikonda](https://adityam.github.io/files/projects/compound-channel/journal/compound.pdf)

Lean now verifies the compact price saddle from continuous concave one-row deadline tails, calculates the optimal certificate masses at every deadline in the eight-symbol model, verifies the eight physical lottery trees on every input, and proves their moment inequality for every real z≥6. The passage to limiting roots and the general physical minimax comparison are on paper. [Compact saddle](../proofs/QueryDeadlinePrice.lean) · [Physical finite witness](../proofs/QueryDeadlinePriceWitness.lean)

The full-simplex exchange question cited above was subsequently resolved negatively on a different finite predicate. [Strict exchange separation](QUERY-FULL-SIMPLEX-GAP.md)
