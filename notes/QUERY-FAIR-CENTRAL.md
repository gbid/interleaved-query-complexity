# A square-root scheduling gap for a five-bit Boolean multiplexer

Every input bit is independent and unbiased. For one row (h,a,b,c,d), the output is h AND MUX(a XOR b,c,d). The multiplexer returns the first data bit on address zero and the second on address one. All probes are individual physical bit reads, all 32 rows are allowed, and all n Boolean outputs are required. No prior knowledge beyond the fair source or auxiliary tests are needed.

The minimum expected number of probes per row is 5/2. At b=⌊5n/2⌋ probes on every input, the optimal limiting probability of joint correctness is

| Scheduling class | Limiting success |
| --- | ---: |
| Any width w_n with 1≤w_n=o(n), including full-feedback serial processing | √11/(3+√11) = 0.52506281… |
| Arbitrary interleaving | 1/2+arctan(√2/3)/π = 0.64021890… |

The difference is about 11.52 percentage points. For a budget 5n/2+x√n+o(√n) the entire optimal unrestricted success curve is the distribution function of (3/2)G−|G′|/√2 for independent standard normals. The sublinear-width curve is the serial CDF F_{3/2,√11/2}(x). Both models have the same fixed-rate reliability exponent for rates in a nonempty interval immediately above 5/2. [Tagged central theorem](QUERY-TAGGED-GAUSSIAN.md) · [Width theorem](QUERY-CENTRAL-WIDTH.md) · [Near-mean reliability](QUERY-CRITICAL-WINDOW.md)

## Fixed joint error

Let B_n(u) be the smallest integer hard budget achieving joint success at least u. For any fixed 0<u<1, the continuous strictly increasing limiting CDF H for either scheduling class gives

    B_n(u) = 5n/2 + H⁻¹(u) √n + o(√n).

Indeed the budgets with centered coefficients H⁻¹(u)−δ and H⁻¹(u)+δ bracket B_n(u) for every fixed δ>0 and sufficiently large n. At u=3/5 the two coefficients have opposite signs. Thus unrestricted interleaving needs **5n/2−Θ(√n)** probes, whereas every sublinear width cap needs **5n/2+Θ(√n)** probes. The strict comparison uses √11<9/2 for the serial value and arctan(√2/3)≥(√2/3)/(1+2/9)=3√2/11>π/10 for the unrestricted value.

## Local decisions and variance

Write g=MUX(a XOR b,c,d). Reading the two address bits and the selected data bit exactly evaluates g in three probes. Reading c,d first resolves g after two probes when they agree and costs four when they differ; both cases have probability 1/2. These two trees have the same mean three and variance zero and one respectively.

These are the extremal variances at optimum. If the first read is an address bit, the residual is a single-address multiplexer. Its address-first strategy costs exactly two. Reading one data bit instead leaves an AND/OR of two independent unknown bits up to complement and costs 1+3/2 on average. If the first read is a data bit, reading the other data bit gives a residual expected cost 1+(1/2)·2=2. Reading one of the address bits instead leaves an AND/OR of the remaining address bit and the second data bit, so the residual expected cost under that order is 1+3/2. Thus in an optimal tree the first choice determines a safe constant-three or a risky fair two/four distribution; symmetries and repeated syntactic implementations do not enlarge the variance range.

For the full five-bit output, h is the unique mean-optimal first bit. Conditional minimization over all residual bit queries gives expected costs 3,3,3,3,5/2 respectively for forcing the first probe to be a,b,c,d,h. At h=0 no further work is needed; at h=1 the residual is g with mean three. The mandatory-tag variance is 9/4 and the optional variance is (1/2)·1=1/2. This gives the two displayed values from the general sharp central theorems.

The unrestricted physical algorithm first reads every h. If the all-safe completion fits, it uses the safe tree throughout. Otherwise it evaluates active rows with the risky tree until the cumulative gain over the all-safe estimate covers the observed deficit, then switches to the safe tree for every remaining row. Truncating at the actual budget preserves the guaranteed completion event. For this fair example the risky increments are a symmetric simple unit walk on the active rows. The reflected Gaussian in the limiting curve therefore also follows from elementary lattice reflection. The converse covers arbitrary interleavings, private coins and guesses.

This ordinary full cube result concerns a fixed known fair input law and central scheduling. The earlier separation between the full simplex of known priors and the worst-input minimax uses a four-symbol equality task or a different promised Boolean encoding. [Earlier minimax theorem and promise limitation](QUERY-CHECKPOINT.md)

## Verification and context

Lean verifies the extremal depths and second moments for every physical exact one-row tree using a table on all 243 ternary bit restrictions. It also checks the five forced-first costs and the explicit attaining safe and risky trees. Foundations independently recomputed the costs and variance extrema with exact rational arithmetic. The multi-row Gaussian limits and the fixed-error inversion are mathematical proofs. The finite checker uses exact integer path counts for the tag-first policy and mean-optimal serial completion at n=16,64,256. [Generic physical tree theorem](../proofs/QueryDepthMoments.lean) · [Fair cube certificate](../proofs/QueryFairCritical.lean) · [Finite comparisons](../checks/check_critical_interleaving.py) · [Independent fair-cube audit](FAIR-CENTRAL-REVIEW.md) · [Independent tagged theorem review](TAGGED-GAUSSIAN-REVIEW.md) · [Independent width theorem review](CENTRAL-WIDTH-REVIEW.md)

Suruga’s Theorem 1 bounds the first-order cost for fixed joint error and a fixed product input law, with possibly different upper and lower bounds. Section 1.4 asks for its exact value. The earlier finite amortization proof derives the first-order endpoints. The expansion above identifies a scheduling-dependent second-order cost for this specific total Boolean predicate, even with a fixed input law. The serial central curve uses the established controlled-variance limit of Chen, Epstein and Zhang. The full-cube theorem carries no claim of bibliographic priority. [Finite amortization proof](QUERY-AMORTIZATION.md) · [Suruga, distributional model and open problem](https://arxiv.org/html/2608.04152v1#S1.SS4) · [Chen, Epstein and Zhang, controlled-variance limit](https://arxiv.org/abs/2106.05472)


Every fixed positive linear cap on concurrent width gives a strict improvement over the sublinear-width limit at every finite centered budget. A cap of ⌊n/2⌋ attains the full unrestricted curve. At n=256 and exactly 640 probes, exact counting gives completion probabilities 0.54400537 for the optimal serial mean-minimizing policies, 0.64070892 for a physical half-width policy and 0.64347114 for the unrestricted tag-first policy. These finite completion figures concern the specified policies. [Linear-width theorem](QUERY-LINEAR-WIDTH.md) · [Independent linear-width audit](LINEAR-WIDTH-REVIEW.md) · [Exact count](../checks/check_critical_interleaving.py)

Hellerstein, Kletenik, Liu and Witter compare adaptive and fixed test orders for the expected cost of evaluating one Boolean function under independent bits. In this example both scheduling classes choose subsequent probes adaptively, and both can achieve the same expected exact cost per copy. The objective here is joint correctness for many copies under a hard budget. Merlis and coauthors study stochastic preemption when each job type determines its duration distribution and analyze the cost of learning those types. Here all rows have the same known distribution, and the post-tag choice changes the remaining duration distribution at equal mean cost. With fixed exogenous durations on one machine, switching the processing order alone preserves the total duration needed to finish every job. [Stochastic Boolean function evaluation](https://arxiv.org/abs/2208.03810) · [Preemption and learning in stochastic scheduling](https://proceedings.mlr.press/v202/merlis23a.html)
