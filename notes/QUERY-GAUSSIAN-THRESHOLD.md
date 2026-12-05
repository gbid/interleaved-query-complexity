# A generic Gaussian threshold for optimal interleaved success

Consider a finite known positive iid query problem. An exact one-row tree T has raw depth vector d_T∈ℕ^X. Assume all minimum-expected-cost exact trees have the same depth vector d, allowing arbitrarily many syntactically distinct optimal policies. Write A=E_p d and σ²=Var_p d. This condition holds for every positive p outside a finite union of proper hyperplanes in the probability simplex. If A<D, then σ>0.

There is a constant λ>0 depending only on the one-row model and law such that for every n, every arbitrary interleaved tree P with any guesses, actual query count N on the random input, and all-output correctness event G,

    E[1_G exp(λ(Σᵢ d(Xᵢ)−N))] ≤ 1.

The same inequality holds after averaging independent private randomness. This bounds the chance of being correct and finishing much faster than the *realized cost of a fixed optimal one-row policy on those same input rows*, with no factor depending on n.

Let S_n=Σᵢd(Xᵢ), and let H(n,b) denote maximum all-output success at pathwise cap b. For every integer b≥0 and every real z≥0,

    Pr[S_n≤b] ≤ H(n,b) ≤ Pr[S_n≤b+z]+exp(−λ z).

For the first inequality run an optimal one-row tree on each row up to the cap, guessing at truncation. For the other, G∩{S_n>b+z} implies S_n−N>z; apply the weighted inequality. In particular for σ>0, uniformly over b,

    H(n,b) = Φ((b−nA)/(σ√n)) + O(log(n+1)/√n).

Here Φ is the standard normal CDF. Take z=λ⁻¹log(n+1) and apply Berry–Esseen to the bounded iid variables d(Xᵢ). The normal density is bounded and changing the budget by z changes the standardized location by z/(σ√n). At b=⌊nA⌋, the limiting optimal all-output success is therefore exactly 1/2 for generic positive laws with A<D. This gives a finite-length distributional comparison beyond the exponent. If σ=0 the same finite sandwich applies and the normal approximation is omitted. [Berry–Esseen inequality](https://encyclopediaofmath.org/wiki/Berry-Esseen_inequality)

## One-sided neighborhood of the tilted local score

Let μ_s(x)=p(x)exp(s d(x)) be an unnormalized one-row mass and give each physical probe discount exp(−s). For a one-row candidate tree T its weighted score is

    J_T(s)=Σ_{x:T correct on x} p(x) exp(s(d(x)−d_T(x))).

Any tree can be pruned to one of a finite catalogue, preserving its outputs and weakly shortening all raw paths. The normalized joint tilted score can therefore be maximized on this finite catalogue for s>0. If T is inexact, J_T(0)<1 by positivity, so J_T(s)<1 near zero by continuity. If T is exact but its mean exceeds A then J_T(0)=1 and J_T′(0)=A−E d_T<0; it again has J_T(s)<1 for all sufficiently small positive s. For an optimal exact T, d_T=d on every raw row, hence J_T(s)=1 identically. Choose λ>0 common to the finite catalogue. Its maximum score at λ is exactly one.

The existing discounted-score product bound is homogeneous in raw masses and holds for arbitrary finite relations and all interleavings. Apply it to μ_λ and discount exp(−λ). On n rows the product raw mass is pⁿ exp(λ S_n); a successful transcript of length N earns exp(−λN). The one-row product upper is 1ⁿ. This proves the claimed finite exponential moment. The fixed-price tensor bound itself is a prior-work ingredient. [Ben-David and Blais, Lemma 5](https://arxiv.org/html/2512.08268v1) · [General formal tensor inequality](../proofs/QueryProduct.lean)

For genericity, list distinct raw depth vectors of pruned exact trees. A tie between two vectors imposes p·(d−d′)=0; the equation is either empty or a proper hyperplane of the simplex. If an arbitrary exact optimal tree has a nontrivial pointwise shortening upon pruning, strict positivity makes the shortened mean smaller, a contradiction. Thus uniqueness of the winning vector over the finite catalogue implies the hypothesis for unrestricted one-row trees as well.

When tied mean-optimal trees have different depth vectors, their centered score J_T can have positive second derivative even though J_T′(0)=0. Thus the raw-vector coupling premise matters. The all-prior moderate-deviation theorem still holds, including exceptional laws. Determining the critical-limit profile at such laws is a distinct question. [All-prior moderate deviations](QUERY-CRITICAL-WINDOW.md)

## A genuine exceptional law

Let X have five symbols of masses (5,2,1,1,1)/10. Allow every subset membership query and require the exact symbol. Then D=3 and A=2. The prefix-code model applies because any binary decision tree gives a prefix code for the identified symbols and all binary splits are available. The two smallest weights can be chosen as deepest siblings, by swapping lighter symbols deeper in an optimal tree and contracting their parent. Iterating this exchange gives the Huffman merge costs 2,3,5,10 in units of 1/10, so total expected cost is at least 2. Two optimal trees attain it. Tree L gives the common symbol depth 1 and all four others depth 3. Tree H gives the five respective depths 1,2,3,4,4. Their variances are 1 and 7/5.

At the exact mean budget b=2n a fixed repetition of either optimal tree has limiting completion probability 1/2. For even n, complete the first n/2 rows by L and observe its cost. If the first-half cost is at most its mean, use L on all remaining rows; otherwise use H. Truncate at the physical cap and guess if necessary. The first- and second-half centered costs jointly converge to independent normal coordinates for each fixed choice of second-half tree. The first-half branch and the total threshold have limiting boundary probability zero. The resulting success has lower limit at least

    1/2 + [arctan(1)−arctan(√(5/7))]/(2π) > 1/2.

Indeed, conditional on a standardized first-half fluctuation y<0, L contributes Φ(−y), while for y>0, H gives Φ(−√(5/7)y). The quadrant integral follows by rotational symmetry of two independent standard normals. One leftover row costs at most four and gives the same odd-n limit. Thus at an exceptional full-support law, feedback achieves strictly greater central success than the generic normal law. Already serial feedback suffices for this improvement. This is compatible with the exact moderate-deviation coefficient at every prior. For a fixed repetition including final guesses, success on S_n>b+4m requires more than m unfinished rows, or is impossible; its probability is at most (1−π)^m after conditioning on the stopping transcript, by using the completed exact local paths of length at most four. Taking m→∞ with m=o(√n) establishes the same 1/2 cutoff for actual success of the two fixed repetitions.

The one-row weighted neighborhood and its full tensor product for every physical tree have been verified in Lean, including early wrong guesses and redundant actions. The genericity hyperplane argument, distributional reading and Gaussian corollaries are mathematical arguments described here. [Weighted one-row neighborhood and operational tensor](../proofs/QueryGenericTilt.lean)

## Polynomial accuracy on an exposed interval of tilted laws

The finite CDF sandwich also gives a geometric sufficient condition for a polynomial-factor reliability bound at a fixed high budget. Start with any physical exact one-row cost vector d and positive source p. For θ>0 put p_θ(x)=p(x)exp(θd(x))/E_p exp(θd), t=E_{p_θ}d, and J=θt−log E_p exp(θd). Assume d is the unique winning depth vector under p_θ and has positive variance. For b=⌊nt⌋,

    n^(−O(1)) exp(−nJ) ≤ e_p(n,b) ≤ O(n^(−1/2)) exp(−nJ).

This can apply away from the original mean and can be checked in the normal cone of the convex hull of exact one-row depth vectors. The hypothesis only asks which vector minimizes linear expected cost at p_θ. For p in the relative interior of one such winning region it holds on a positive initial θ interval by continuity.

For the converse use the weighted inequality under p_θ at its price λ>0. Every capped solver has probability at most exp(−λ z) under p_θ of being correct on S_n>b+z. For z=λ⁻¹log n and a sufficiently large *constant* interval length L, Berry–Esseen gives Pr_{p_θ}(b+z<S_n≤b+z+L)≥c/√n: at a shift O(log n) from the mean the normal increment is comparable to L/√n and dominates the two uniform approximation errors when L is large. Thus the probability of actual error on that interval is at least c/(2√n) for large n. Returning to p costs at most exp(nJ+θ(z+L)+O(1)). For the upper, sequentially repeat d. Under p_θ any interval of fixed length has mass O(1/√n) by the same uniform Berry–Esseen bound. Partition S_n>b into unit intervals, return to p, and sum the resulting geometric series with ratio exp(−θ). This proves the claimed finite precision. It does not assert a matching exact polynomial prefactor for the unrestricted optimum.

The lower is a capped ordinary tree and the upper bounds every such tree directly. Both finite CDF statements now pass Lean. The generic coupling and exceptional fixed-repetition comparison also passed nonauthor mathematical review. [Finite CDF endpoints](../proofs/QueryGenericCDF.lean) · [Referee report](GAUSSIAN-THRESHOLD-REVIEW.md)
