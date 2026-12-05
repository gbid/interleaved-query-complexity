# Independent audit and complete swapped-source compound reliability curve

The finite 7/9 versus 4/5 game checks. The fixed positive two-source separation, reflected-walk tilt and previously claimed exact interval also check. The same ternary scanner achieves the exact optimum at all budget rates. A prefixwise lower bound supplies the missing interval while keeping the true adversary a fixed mixture of two iid sources. [Finite game](QUERY-COMPOUND-GAP.md) · [Positive sources and scanner](QUERY-POSITIVE-COMPOUND.md)

## Finite game

At mass s on equal raw words, guessing the most likely of the three labels on an untouched row succeeds with probability at least max(s,(1−s)/2). On the probed row either always guess N or always guess the exception named by the observed bit. With a first-bit probe the better success is at least max(s,1−s). The product has minimum 2/9 over s∈[0,1]. For the specified witness law all three untouched labels are equiprobable, and given either possible probed coordinate the most probable label on its row has mass 2/3. Independence remains after the single probe, so an arbitrary joint guess cannot improve the product.

In the proposed 1/5 versus 4/5 mixture, both components give exactly the same observation law for any selected probe. The posterior mixing weights are unchanged. The four possible types for the probe-consistent joint outcomes have masses 1/5 for (N,N), 1/10 for each (N,exception), 1/5 for (exception,N), and 1/5 for each (exception,exception). Thus maximum joint success is 1/5 at every observation. An ignored probe also covers early stopping. The universal strategy's on-input success is 1/5 in all three cases of zero, one or two exceptional rows. It follows that the known-prior and common failures are exactly 7/9 and 4/5.

## Complete ternary formula

Retain the two fixed one-copy sources (c,A,B) and (c,B,A) with c>0, A>B>0, c+A+B=1. Write d=√(AB), h=c+2d, z₀=√(B/A), G=c+d+B, u=B/G and v=d/G. Define

    Φ(a,b;x)=a^(1−x) b^x / ((1−x)^(1−x) x^x).

At n copies with budget floor(tn), let eₙ be the smallest worst-of-the-two guessing error of one common policy. For 0≤t<2 put x=2−t. The limiting nth-root of eₙ is

| Shortfall | Common error base |
|---|---|
| 0<x≤u | Φ(c+d,d;x) |
| u≤x≤v | G z₀^(−x) |
| v≤x<A | Φ(c+B,A;x) |
| x≥A | 1 |

Endpoint expressions agree where rows meet. At t≥2 every copy can be solved exactly. For sublinear positive shortfall with 1≤2n−budget=o(n), the base is c+d as proved in the source note. With the source separately known the base on 0<x<A is Φ(c+B,A;x), and equals one at x≥A. Thus source uncertainty changes the exponential rate only below v, even though the source-independent scan has to operate everywhere.

## Lower bound from two consecutive blocks of first visits

Fix a physical policy and its independent random tape. List rows in the order they are first probed. Extend a stopped policy by probing every unvisited row in a fixed order. The first chosen exception of each new row is a function of earlier raw rows and the tape. Indeed revealing the complete labels of earlier visited rows permits replay of every intervening probe and captures any interleaving. Under either iid law the successive complete raw labels revealed in this order have the original product law. This follows inductively because the next chosen index is determined without its label.

On any path let H be the number of positive first probes including those in the extension. Certifying every row in the original experiment would require at least 2n−H probes: first misses leave the common and the other exceptional symbol indistinguishable. In an original stopped leaf that lacks a certificate, conditioning under either fixed positive source leaves at least its minimum atom η=min(c,B) of probability of a wrong guess on an unresolved row. The transcript imposes per-row restrictions, so this applies to arbitrary joint guesses. Consequently average guessing error over the two sources is at least η times the mixture probability of H<2n−floor(tn).

Split the first visits after m. On a given raw prefix w choose the sign σ(w) maximizing the prefix likelihood. Its value is at least the geometric mean of the two, h^m q^m(w), where q=(c,d,d)/h. For any continuation given w under this fixed sign, the conditional probability of an early hit on the next new row is at most A. Its number H₂ of hits in the remaining n−m rows is stochastically dominated by Bin(n−m,A). To couple, test independent uniforms against the predictable hit probabilities and, with additional randomness, sample the actual raw symbol consistent with each hit or miss. The sign selection at each prefix only drops a nonnegative summand in the actual mixture lower bound. It never replaces one physical source by another midway along a raw word.

Under q the conditional probability of an early hit on every first visit is exactly d/h. Hence for all nonnegative integers j,k with j+k<2n−floor(tn),

    eₙ ≥ (η/2) h^m Pr[Bin(m,d/h)≤j] Pr[Bin(n−m,A)≤k].

This bound is uniform over the chosen tape and remains valid after averaging over policy randomness. The m=n and m=0 endpoints give the geometric and known-source lower bounds. For u<x<v take θ∈(0,1) with x=θu+(1−θ)v, m=θn+O(1), j=um+O(1), k=v(n−m)+O(1). Subtract a bounded number of hits to enforce the strict budget inequality. The two binomial lower tails are in their proper large-deviation branches since u<d/h and v<A. Stirling's formula gives base Φ(c+d,d;u)^θ Φ(c+B,A;v)^(1−θ). At the common tilt z₀, these factors are G z₀^(−u) and G z₀^(−v). Their weighted geometric mean gives the middle row of the table.

## Matching scanner upper bound

On each row, predict the exception observed more often among completed rows, then test the other exception when needed. A completed row reveals its raw symbol even in the event of two misses. In the conceptual full scan H is exactly the number of saved probes, so its physical truncated version errs with probability at most Pr[H<2n−floor(tn)]. Under the geometric mean density, multiplying a word weight by z^H assigns predictable row weights c,dz,d for the common, predicted, and other outcomes. Their sum g₁(z)=c+d+dz is independent of history. Dividing by g₁^n gives an honest tilted probability. Either source likelihood divided by the product geometric mean is bounded by λ^K with λ=√(A/B) and K the absolute difference in the two exception counts.

At K>0 a predicted exception increases K and the other decreases it, so the one-step multiplicative factor in E[λ^K] is α=(c+dzλ+d/λ)/g₁=g₂/g₁, where g₂(z)=c+B+Az. At K=0 either exception raises K by one, yielding the finite factor β=(c+(dz+d)λ)/g₁. Thus E[λ^(K_next)]≤max(1,α)E[λ^K]+β. For any fixed 0<z≤1 the n-step expectation is at most (1+nβ)max(1,α)^n. This holds on both sides of z₀ and at equality. Consequently the scanner lifetime hit moment under either original source is at most (1+nβ)max(g₁(z),g₂(z))^n.

Markov's inequality at any fixed z<1 upper-bounds the overflow base by max(g₁(z),g₂(z))z^(−x). The lines cross at z₀ and g₁ is larger to its left. The first branch minimizes at z=x(c+d)/(d(1−x)) for x≤u. The second branch minimizes at z=x(c+B)/(A(1−x)) for v≤x<A. The middle interval minimizes at their common kink z₀. For x≥A the known-source lower already has base one. This proves the claimed all-rate optimum. The terminal choice of σ in the lower and the history-dependent scanner in the upper have different roles.

The strict early-rate advantage over the known-source base can also be seen at x=u. Multiplying the log ratio there by G gives (c+d)log((c+d)/(c+B))+B log(B/d)>0. The first term exceeds d−B and the negative of the second is smaller than d−B. For u<x<v the known-source tilt differs from z₀, so its optimized tail base is strictly smaller. The concrete priors give u=1/10, v=3/10, A=9/16.

## Verification

The source's positive-prior guessing factor and physical deadline argument agree with the first-visit proof above. The convex-family extension follows from bilinear minimax because independent random first choices produce iid Bernoulli savings, and the minimizing full-support law witnesses the matching lower up to its least atom. The finite minimax example and all-rate extension concern a restricted compound family. They leave the full-simplex asymptotic exchange question open.

Lean verifies the prefixwise fixed-mixture summation inequality, the stable/unstable drift iteration, and the common-tangent algebra. An independent exact Bellman enumeration over every full-feedback first-probe choice checks the two-block lower for all 209 combinations of horizon 1 through 6, phase boundary and hit allowance in each phase for the concrete priors. The physical-to-sequential reduction, stochastic domination, binomial limits and complete all-rate theorem are paper proofs. [Lean checks](../proofs/CompoundPrefix.lean) · [Exact two-phase enumeration](../checks/check_compound_bridge.py) · [Source deadline theorem](QUERY-DEADLINE-CONVOLUTION.md)
