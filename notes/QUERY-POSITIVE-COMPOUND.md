# Fixed positive iid priors require incompatible query policies at exponential scale

Use raw symbols c,a,b, output zero on c and one on either exception, and local equality tests for a and b. The two fixed priors are p₊=(6,9,1)/16 and p₋=(6,1,9)/16 in c,a,b order. Every atom of either prior is at least 1/16. For all 63/32≤t<2 and positive n, every common randomized solver at cap ⌊tn⌋ has worst error on the two iid laws at least (9/16)ⁿ/4. For each of the separately known priors there is a physical algorithm whose error is at most (21/40)ⁿ. Thus the exponential separation holds between two fixed laws with a uniform lower bound on every atom, at a fixed positive rate where both errors can decay exponentially.

## Geometric mean lower

Let q=(1/2,1/4,1/4). For every full raw word x, the arithmetic mean of p₊ⁿ(x) and p₋ⁿ(x) dominates their geometric mean (3/4)ⁿqⁿ(x). This pointwise comparison holds before optimizing the algorithm. Under q, the least probability of failing to certify one copy at its one-probe deadline is 3/4. A positive first probe certifies the exception. A negative probe leaves c and the other exception indistinguishable. At cap below 2n the interleaved certification tensor therefore gives uncertified probability at least (3/4)ⁿ for every adaptive tree. Equivalently, on first visits to rows the chosen exception has conditional hit probability 1/4. Complete any unvisited rows in a prescribed order. On the event all first probes miss, each row needs two probes to certify, which the cap prohibits. Because q has minimum atom 1/4, conditional guessing on every unresolved physical leaf still errs with probability at least 1/4. Multiplying the two lower bounds gives the claimed (9/16)ⁿ/4, for arbitrary private tapes and joint guesses. [General last-probe tensor](../proofs/QueryDeadlineCritical.lean)

## Known source

Test the more probable exception first on each row. When that test misses, query the other exception to complete the row. Stop and guess if the resulting computation would exceed the physical budget. Completion has cost 2n−H for H binomial(n,9/16). Thus an overrun at t≥63/32 implies H<n/32, including the integer floor. Markov's inequality at the tilt 1/16 gives

    Pr[H<n/32] ≤ [16^(1/32) (7/16+(9/16)/16)]ⁿ = [16^(1/32)·121/256]ⁿ < (21/40)ⁿ.

Indeed 16^(1/32)=2^(1/8)<11/10, and (11/10)(121/256)<21/40. The separated bounds differ in their bases by a factor at least 15/14. A common fixed scanner which alternates its first choices also has exponentially decaying failure throughout this interval, since its mean early-hit fraction is (9+1)/32=5/16. Its two alternating half-samples each have independent Bernoulli hits.

## Exact common exponent on an open interval

For arbitrary positive swapped priors p₊=(c,A,B) and p₋=(c,B,A) as below, set d=√(AB), h=c+2d, and x=2−t. For

    0 < x < B/(c+d+B),

the optimum common failure probability has limiting nth-root base

    (c+d)^(1−x) d^x / [(1−x)^(1−x) x^x].

The corresponding optimum for either separately known source has base (c+B)^(1−x) A^x / [(1−x)^(1−x) x^x]. For the concrete fractions above the common formula holds throughout 1.9<t<2.

For the converse apply the same geometric comparison to the *entire* optimal symmetric certificate tail, rather than only the last-probe bound. Under q=(c,d,d)/h each row needs either one or two tests and the optimum chance of single-probe certification is d/h. Therefore its physical optimal failure lies between min(q) and one times the lower binomial tail Pr[Bin(n,d/h)<2n−⌊tn⌋]. This follows from the arbitrary-interleaving deadline convolution and from a matching sequential first-test scanner. Multiplication by hⁿ and the binomial type limit give the displayed lower. On the given interval x<d/h, since B<d and c+d>0, the binomial lower-tail formula has the indicated branch. Each known-source calculation applies the identical two-duration argument with success chance A. [Operational deadline inequality](../proofs/QueryDeadlinePhysical.lean)

For the upper, use the same majority-first scanner as in the next section. Define K as the absolute difference of the two exception counts seen so far and H as the number of early hits. Fix 0<z<√(B/A). Give a common observation weight c, a favored observed exception weight dz, and an observed opposite exception weight d. The three weights sum to g=c+d(1+z) for every history. Their normalized values generate a genuine law on all full raw words; its unnormalized word weight is the geometric-mean density times z^H. Put λ=√(A/B)>1. The likelihood of either original law relative to the geometric mean is at most λ^K. At positive K the weighted transition expectation of λ^K is a factor

    α=(c+dzλ+d/λ)/g < 1

times its current value. The inequality is equivalent to zλ<1. At K=0 this expectation is bounded by the fixed constant (c+d(1+z)λ)/g. Iterating the drift yields a uniform bound E[λ^K]≤1+C/(1−α), independent of n. Thus under either original source E[z^H]≤C′gⁿ. Physical overflow H<2n−⌊tn⌋ has exponential base at most g z^(−x) by Markov. The geometric lower-tail optimizer is z=x(c+d)/(d(1−x)). It lies in (0,1/λ) exactly on the stated interval. At this z, g z^(−x) is the displayed base. All constants are chosen after fixing the rate and before sending n to infinity.

The same price at z=1/λ also has at most linear, hence subexponential, growth in E[λ^K] and extends the formula to x=B/(c+d+B). The open interval already suffices for the separation. When x exceeds that cutoff the argument does not determine the full curve. The convexity of the geometric comparison term in the mixture weight prevents an automatic interpolation across the two price regimes.

## Exact last-probe window for arbitrary swapped positive priors

More generally take p₊=(c,A,B), p₋=(c,B,A) for c>0 and A>B>0 with c+A+B=1. Write d=√(AB), h=c+2d. The geometric-mean density is hⁿqⁿ for q=(c,d,d)/h. For any b<2n the same argument gives lower min(q)(c+d)ⁿ on the common failure.

For the matching upper at budgets b=2n−jₙ, 1≤jₙ=o(n), choose the first probe as the exception observed more often among the **completed raw rows**, breaking ties in a fixed direction, and finish that row exactly with a second probe whenever necessary. Completion exposes the raw symbol. A first-probe positive saves one probe; until completion is cut, this is a physical sequential scanner. On every word, with H the number of early hits of the *untruncated* scanner, the absolute difference of the two exception counts never exceeds H+1. A common observation leaves the difference unchanged. An observation of the predicted exception increases its magnitude by at most one and counts as a hit. An observation of the other exception decreases its magnitude or changes zero to one. Hence, on overflow, H<jₙ and each source's likelihood relative to the product geometric mean is at most (A/B)^(jₙ/2). Under q the conditional chance of the selected exception is d/h on every new row, independent of all past observations; H has the binomial(n,d/h) distribution. Consequently

    Prₚ[overflow] ≤ (A/B)^(jₙ/2) hⁿ Pr[Bin(n,d/h)<jₙ]
                  = exp(o(n)) (c+d)ⁿ.

For each separately known pₛ the first-favored scanner and its own last-probe lower give the exact base c+B in the same window. Thus the restricted compound base is exactly c+√(AB), strictly larger than c+B. Positivity on the fixed sources is needed in the posterior loss transfer.

## Convexification restores the common exponent

The convex hull of these two priors already behaves differently from the pair. Every law in their hull has common-symbol mass c. A common scanner chooses its first exception independently and uniformly on each row, then queries the other if necessary. Under every iid law in the entire hull its early-hit count is binomial(n,(1−c)/2). The midpoint prior splits the exceptional mass exactly equally, so its optimal one-row one-probe certification chance equals (1−c)/2. Deadline convolution and its positive minimum atom give the same physical failure tail to within a fixed factor. Both the known supremum and the optimum common error therefore have the same exponential base on the whole convex segment, including at the positive-reliability budgets above. In particular compensating by another prior is essential even on this one-dimensional uncertainty set.

More generally, for any compact convex family of strictly positive laws on this ternary model, a single randomized first-probe choice suffices. For first-a probability y, its early-hit probability under p is y p(a)+(1−y)p(b). The compact bilinear minimax theorem gives a y maximizing its minimum over the family and a p minimizing max(p(a),p(b)), with the same value v. The iid common scanner’s error is at most the lower tail of binomial(n,v) for every member, while the minimizing prior lower-bounds true errors by its least atom times that tail. This conclusion covers all global caps. The same proof applies to the two-duration exhaustive class using its one-copy (D−1)-probe certification game and a compact convex family of normalized one-copy laws. A family containing singular laws needs the smoothing qualifications of the earlier deadline theorem. This convex-family corollary has a paper proof; the finite-family exponential gap above is operationally verified. [Two-duration theorem](QUERY-DEADLINE-CONVOLUTION.md)

The full-simplex absolute problem remains open. On this particular predicate fixed positive priors with p(c) approaching one already give supremum base one. More generally, a comparison of a mixture to hⁿqⁿ with h≤1 cannot alone give a common-policy lower larger than the **supremum** of all known-iid error bases, since q itself belongs to that supremum. The strictly positive example rules out universal individual-prior exponent guarantees as a route to proving absolute equality. [Main comparison](QUERY-EXCHANGE-SCOUT.md) · [Earlier singular example](QUERY-COMPOUND-FACES.md) · [Competing parameter-specific risks in composite testing](https://www.eng.tau.ac.il/~meir/articles/43%20Universal%20composite%20hypothesis%20testing%20a%20competitive%20minimax.pdf)


The finite positive-source separation over the entire 63/32≤t<2 interval is verified end to end by Positive.separated. It covers both physical scans and every capped private lottery on all raw words. The general closed-form positive-source exponent above has a separate Lean-checked reflected-walk drift and finite-horizon tilted moment bound. The identification with the physical empirical-count scanner, the binomial type limit and the final symbolic optimization in that closed form remain paper arguments. A separate exact rational program checked four complete adaptive finite games and both likelihoods and the uniform drift inequality on all 3,280 paths through length seven. [General physical lower](../proofs/QueryCompoundPositive.lean) · [Both sides at all stated real caps](../proofs/QueryCompoundPositiveScan.lean)

[Reflected drift and tilted moment](../proofs/QueryCompoundDrift.lean) · [Independent finite enumerator](../checks/check_compound_positive.py)

## Completion of the full compound curve

The independent referee derived the intermediate and remaining branches. Put z₀=√(B/A), G=c+d+B, u=B/G and v=d/G, with x=2−t. For 0<x≤u the base is the low-x binomial expression above. On u≤x≤v it is G z₀^(−x). For v≤x<A it is the known-prior binomial expression, and for x≥A it is one (within the physically relevant budget interval). At t=2 all rows can be certified and the base is zero. The earlier high-budget assertion is the first of these branches. Their prefix/suffix lower applies to arbitrary adaptive interleaving. They verified the new prefix and moment inequalities in Lean and checked 209 finite Bellman games with rational arithmetic. The scanner correspondence and asymptotic binomial transfer in the general parameter formula remain paper arguments. [Independent proof and formal scope](QUERY-COMPOUND-REVIEW.md)

The full-simplex exchange question cited above was subsequently resolved negatively on a different finite predicate. [Strict exchange separation](QUERY-FULL-SIMPLEX-GAP.md)
