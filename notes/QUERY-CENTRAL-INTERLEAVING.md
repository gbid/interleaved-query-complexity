# Interleaving improves central success even where the sequential exponent is optimal

For identification of one of five symbols with masses (5,2,1,1,1)/10 by arbitrary subset membership queries, let the all-input cap be 2n. Even full feedback of all earlier raw inputs to a sequential solver yields limiting optimal all-output success only

    √(7/5)/(1+√(7/5)) = 0.541960

Reading all common-symbol tags first and choosing a single strategy for the remaining rows attains at least

    1/2 + arctan(√(2/5))/(2π) = 0.589754

These are central-window constants at the optimal expected cost A=2. At every sufficiently close fixed rate *above* A both models have the same reliability exponent by the general local theorem. This example separates the two scheduling models precisely on the Gaussian scale. [Generic Gaussian and local coding model](QUERY-GAUSSIAN-THRESHOLD.md) · [Local sequential optimality](QUERY-CRITICAL-WINDOW.md)

## Central limit for serial physical queries at every positive law

Suppose A<D. Let l>0 and h≥l be the minimum and maximum standard deviations over one-row exact trees of mean A. Write L_n(b) for optimal serial joint success with cap b. The upper permits the largest serial class: choose one possibly inexact one-row tree before starting that row, in arbitrary dependence on every previous complete raw row, with arbitrary private randomization. Commit a row output before proceeding. The lower uses only past observed costs. For b_n=nA+c√n+o(√n),

    lim L_n(b_n)=F(c),
    F(c)=2h Φ(c/h)/(h+l)                 if c≤0,
    F(c)=1−2l Φ(−c/l)/(h+l)              if c≥0.

The controlled-variance limiting probability is classical; the reduction from capped physical queries and arbitrary guesses to the collection of exact minimum-mean costs is specific to the query problem. Chen, Epstein and Zhang study adaptive bandit choices with common mean and variance in a fixed interval; the paper derives limiting asymmetric densities for utilities with different curvature on either side of a threshold. The elementary smoothed verification below handles the discontinuous deadline objective directly. [Chen, Epstein and Zhang](https://arxiv.org/abs/2106.05472)

For each pruned one-row tree T choose a replacement m(T). If T is exact and has minimum expected cost, keep T. Otherwise use a fixed optimal exact tree. For a common λ>0,

    E[1_{T correct} exp(λ(d_m(T)(X)−d_T(X)))] ≤ 1

for every T. This follows by the same finite-catalogue calculation as the generic weighted theorem. Inexact trees start strictly below one at zero; strictly suboptimal exact trees have strictly negative derivative there; unchanged trees give one. A bigger unpruned T can first be shortened while retaining its output so the inequality still holds with its original cost on the right. Multiplying conditional inequalities along the serial strategy yields a weighted success moment at most one with sum of replacement costs minus actual costs. The replacement choice is predictable from past raw rows and the private tape. Thus the original optimal success at b is at most the maximum controlled optimal-tree completion probability at b+z, plus exp(−λz); take z→∞ with z=o(√n). Conversely any predictable choice using only the actual past costs of mean-optimal trees can be stopped at the cap, obtaining at least its exact-completion probability. There is no cost for observing old raw inputs in the *upper* benchmark.

For the optimal replacements, the centered increments Y have conditional mean zero, bounded magnitude by Q, and variances in [l²,h²]. At each step strategies attaining both endpoints are available. Let F(t,x)=F(x/√t) for t>0, where x is remaining centered margin. It is increasing and twice continuously differentiable in x, with F_xx positive when x<0 and negative when x>0. Its first derivatives agree at zero since both branches have density 2φ(0)/(h+l); both second spatial derivatives vanish there. Direct differentiation gives F_t=(1/2)max_{l²≤v≤h²}v F_xx. On every strip ε≤t≤2, spatial second derivatives are uniformly Lipschitz and the needed time and mixed derivatives are bounded, by the Gaussian formulas on both sides. For fixed ε>0 a Taylor expansion gives

    E[F(t−1/n,x−Y/√n) | past] ≤ F(t,x)+O_ε(n^(−3/2)).

Choosing an available extremal variance according to the sign of x gives equality up to the same error. Summing n steps with t initially 1+ε establishes convergence of the best smoothed terminal payoff to F(1+ε,c), including uniformly for c_n→c. For the actual event x≥0 use the upper majorant F(ε,x+δ)/F(ε,δ) and lower minorant F(ε,x−δ)−F(ε,−δ) with δ=ε^(1/4). Send n→∞, then ε↓0. The sign strategy uses only the previous centered costs. This also handles the strict or weak integer budget boundary.

## The five-symbol separation

All pruned optimal identification trees must have one of the two depth distributions in the Gaussian-threshold note. Here is a short independent enumeration argument. A full binary tree with five labelled leaves has shape-depth multiset (1,3,3,3,3), (1,2,3,4,4), or (2,2,2,3,3), by splitting its root 1+4 or 2+3. Any non-full branch can be shortened. By exchange, depths are weakly increasing as probabilities decrease along the assigned symbols, apart from ties. The first two multisets have minimum possible costs 2, and the third has cost at least 2+2/10. Computed variances for the first two are respectively 1 and 7/5, giving the displayed exact serial value F(0).

For the interleaved upper on error, reveal all common-symbol tags for n probes and let H count uncommon rows. If 2H≤n, identify every such row with two more probes using the balanced tree. If 2H>n, identify them with the chain having conditional excesses −1,0,+1 over two further probes with probabilities 2/5,1/5,2/5. Truncate and guess at the cap. For each raw row set Z_i=2h_i−1, where h_i indicates an uncommon row, and Y_i equal to that chain excess on uncommon symbols and zero on the common symbol. Both have mean zero, Var Z_i=1, Var Y_i=2/5, and Cov(Z_i,Y_i)=0. Thus the two centered sums scaled by √n converge jointly to independent Gaussians of these variances. Completion occurs whenever ΣZ_i≤0, or ΣZ_i>0 and Σ(Z_i+Y_i)≤0. Its limiting probability is the displayed wedge by rotational symmetry. Guesses can only improve success. The inequality is strict without floating point: arctan(r)≥r/(1+r²) for r=√(2/5)>3/5 and π<4, so the wedge exceeds 1/2+3/56. The serial value is below 6/11 since √(7/5)<6/5.

The all-prior serial limit and this central separation are paper-level statements. The finite weighted same-input argument in the generic case already has a Lean proof. No novelty is claimed for the nonlinear central limit of adaptive variance choices. The raw-query reduction and advantage from opening rows before committing their local trees are the additional steps.

An independent nonauthor checked the serial cost replacement, diffusion signs, smoothing, tag wedge and the exact physical convention. The full finite weighted serial replacement over arbitrary raw-feedback plans also passed Lean. A later tagged theorem gives the exact unrestricted value 0.6795085 for the five-symbol source. [Independent report](CENTRAL-INTERLEAVING-REVIEW.md) · [Physical replacement](../proofs/QuerySerialReplacement.lean) · [Exact unrestricted curve](QUERY-TAGGED-GAUSSIAN.md)
