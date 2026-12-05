# A total Boolean output retains the full-simplex exchange gap

A row is one of the eight atoms (x,z) in {0,1,2,3}×{0,1}. Its answer is z. Four unit probes test x against a specified raw symbol. Three other probes are keyed by the original class c(0)=c(1)=0, c(2)=1, c(3)=2. Probe j returns one exactly when z=1 and c(x)=j. The relation is total on all eight atoms. The tests can equivalently be viewed as coordinates of a seven-bit promise encoding. The following claims concern these seven specified tests.

At t'=1+9931/5000, for every separately known iid prior and every n a capped program has physical all-output error at most exp(−0.0489n). Every common randomized program instead has worst-word exponential failure rate at most 0.048805. The same positive exponent gap persists even when each row returns just one bit. [Original separation](QUERY-FULL-SIMPLEX-GAP.md)

## Known-prior program

Use the marginal of x, which can depend arbitrarily on z within a row. One of the two exact scanners of the ternary theorem has overflow probability at most exp(−0.0489n) at the old deadline. After each row's class has been obtained, call that keyed probe. Its response is exactly the required bit for every atom. Pathwise total depth is the sum of the old scanner depths plus n. Cutting it off at floor(t'n)=n+floor(tn) has error at most the old overflow probability. Alternatively use the capped ternary solver as it stands and call all n keys according to its label guesses. Whenever its class vector is correct the result is correct, and its maximum depth increases by n.

## Converse under planting

Fix a deterministic Boolean program and plant z=0 in every row. Each ordinary raw equality probe is simulated faithfully and each keyed probe gets zero for free. At a resulting leaf let S_i be the remaining possible raw symbols given its raw probes and let J_i be the set of distinct keys tested on that row. The transcript is a Boolean certificate exactly when c(S_i) is contained in J_i for every i. Indeed (x,1) with x in S_i remains permissible just when c(x) was never tested. Permissible atoms across rows form a product set at each deterministic transcript.

Whenever this Boolean certificate exists, S_i is nonempty. Query all but one of its possible classes by raw equalities, prioritizing the exceptional singleton classes and leaving the ordinary class to the end if present. At most |c(S_i)|−1 probes identify the correct ternary class. Across all rows the number of these new probes is bounded by the number of keyed probes originally executed minus n. The resulting raw solver skips all keyed probes, appends the local identifications at such leaves, and stops without a claim at any other leaf. Cut this solver off at the *old* cap. Every certifying planted path stays within the old cap along the entire simulated prefix and suffix, regardless of which other paths were cut. The original ternary certification failure under the hard correlated pair law therefore lower-bounds the planted Boolean certification failure. Stopping, extra probes on settled rows, and arbitrary interleaving are covered. For an odd extra coordinate fix x=0 on the Boolean input; the earlier projection allows floor(t(2m+1)) on the 2m retained raw symbols. [Paired finite certification converse](../proofs/QueryPairConfiguration.lean) · [Slack for odd lengths](../proofs/QueryPairLimit.lean)

## Exact finite worst-input comparison

Let E and E′ denote optimal worst-input all-output failure under the original and Boolean models. For every n,b we have

    E(n,b)/(4n+1) ≤ E′(n,b+n) ≤ E(n,b).

The known-program lift above gives the upper inequality even for worst words. For the lower, fix an arbitrary Boolean tree and a raw word x. Its planted input is (x_i,0) in each row. When its planted transcript is uncertified, there are a row i and a symbol a∈S_i with c(a) outside J_i. Replace only this row by (a,1). All raw answers along the planted transcript still agree since a∈S_i. All keyed answers remain zero since key c(a) was never tested there. The planted input and the replacement have different correct Boolean vectors and exactly the same deterministic transcript. At least one of their actual output error indicators is one. If the planted path was certified, the raw simulator above answers all classes correctly. For each tape and raw x this proves

    1{raw error at x} ≤ 1{Boolean error at plant(x)}
                       + Σ_{i,a} 1{Boolean error at neighbor(x,i,a)}.

The 4n neighbors are defined independently of the tape. Averaging over the original lottery and taking the worst raw word gives the lower inequality at the exact same n, including odd lengths. This replaces any rare-contamination argument for worst-word guessing. The entire worst-input exponent curve is shifted by exactly one query per row.

The same lower transfer recovers the *supremum* of known-iid error bases at each rate. Fix any raw prior p, possibly singular, and let μ put mass (1−δ)p(x) on each all-zero tag (x,0), together with uniform contamination of total mass δ across all eight atoms. For every fixed i,a the neighbor map preserves all coordinates except i; recording the old x_i alongside its image makes it injective. The μⁿ mass at its image is at least (δ/8)(1−δ)ⁿpⁿ(x). Therefore its integrated error term is bounded by at most four times μⁿ error divided by that coefficient. The planted map is already injective. The checked finite conclusion for any capped Boolean tree and its raw simulator is

    (δ/8)(1−δ)ⁿ E_raw(p, simulator) ≤ (16n+1) E_bool(μ, original tree).

Each Boolean algorithm may be chosen for this particular μ. First take the copy limit at fixed p,δ, then δ↓0, then the supremum over raw p. This gives the lower envelope bound. The upper direction uses the raw marginal of every Boolean prior. Thus the two least-favorable separately-known iid reliability curves also coincide after the shift. [Finite density inequality](../proofs/QueryBooleanLiftDensity.lean)

More generally the same construction applies to a finite class map whenever every nonempty residual set can be exactly classified using at most its number of possible labels minus one original probe per path. Singleton tests for all nondefault classes guarantee this property.

## Kernel scope and primary comparisons

Lean checks the pathwise simulator, recovery costs, the finite sum over 4n neighbors, arbitrary private lotteries, product marginalization for the known-prior program, the exact floor identity and the final eight-atom separation at every sufficiently large ordinary length. The finite density inequality for the full shifted iid envelope also passed Lean; taking limits and suprema is the remaining paper-level step. [Simulation](../proofs/QueryBooleanLiftReplay.lean) · [Pathwise error](../proofs/QueryBooleanLiftBound.lean) · [Known iid bound](../proofs/QueryBooleanLiftKnown.lean) · [Worst finite programs](../proofs/QueryBooleanLiftWorst.lean)

Ben-David and Kothari use a Boolean gadget in a composition lower bound and study sabotage witnesses with ambiguous completions. The STACS 2024 randomized-composition paper defines product-prior bias for a decision tree and compares it with sabotage complexity. These objectives differ from preserving all-output failure throughout the hard-budget reliability curve under a fixed additive cost per copy. The composition papers do not settle the claimed specific finite comparison; the audit does not establish historical priority. [Sabotaged and composed functions](https://arxiv.org/abs/1605.09071) · [Randomized query composition and product distributions](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.STACS.2024.56)

Independent review confirmed the early-stop simulation and the shifted known-prior comparison. It also proves that every extension of these same seven test coordinates to the entire Boolean cube fails to have the positive known-prior reliability exponent at this budget. The all-zero unpromised row needs at least three queries for certification regardless of its chosen output. Under an iid source that puts mass 999/1000 there and the remaining mass uniformly on the other 127 rows, even optimal all-output success is exponentially small. Thus a full-cube separation would require a different construction or budget. [Independent review and obstruction](BOOLEAN-EXCHANGE-REVIEW.md)
