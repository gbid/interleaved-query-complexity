# Sublinear numbers of unfinished rows give the sequential deadline exponent

Consider n independent copies of a finite query problem under one known strictly positive input law p. There are Q exhaustive binary unit-cost probes and a total output relation. Let D be minimum worst-case exact depth. Say that a row is open as soon as the program first probes it, and remains open until its observed answers certify some valid output. Rows never probed do not count. A controller may inspect a previously certified row again, remember its entire history, use private coins, stop early, and guess outputs. Width bounds the number of open rows on every input, every private tape and every prefix. The cap floor(nt) bounds physical probes on every path.

For 1≤wₙ=o(n), let eₙ be the smallest all-output error among controllers of width at most wₙ. For each 0≤t<D,

    limₙ −(log eₙ)/n = Rseq(t),
    Rseq(t) = sup_{s≥0} [s t − log min_T Eₚ exp(s depth_T)],

where the minimum is over exact one-row trees. In particular every sublinear width has the same exponent as committing to one fixed one-row policy. On the explicit total Boolean function of five fair bits, every such controller has limiting optimal exponent at most log(100/57) at t=35/9; a fully interleaved controller attains at least log(16/9). Thus any family attaining a strict exponent improvement over the sequential value at all sufficiently large n has worst-path width Ω(n). [Exact moment product and fair-bit comparison](QUERY-RISK-SENSITIVE-COMPARISON.md)

## A chronological partition of the simulation

Fix a deterministic capped solver. Halt immediately when all rows certify. If it stops before certification, complete it to an exact decision tree: first finish every already open row with an exhaustive scan, then take unstarted rows one by one. The extended path has width at most max(1,wₙ). Its total probe cost C is at most floor(nt) whenever the original solver certified within the cap. A globally known root is trivial, and t<D excludes it.

Reveal independent raw rows in the order the extended controller first touches them. At each first touch assign the next fresh raw value to the requested still-unseen physical coordinate. This deferred assignment gives exactly the original iid input experiment. Indeed each such coordinate is selected from past observations and its unseen value has conditional law p, independently of remaining unseen values. At termination every coordinate has been assigned because the common root is uncertified. The mapping from a stream of n fresh raw values to the final physical word is a bijection: from the complete physical word replay the deterministic algorithm and recover the same stream. A fixed tie order is used in the completion.

Split the fresh stream into m consecutive groups with sizes kᵢ differing by at most one. Conditional on the full raw values of earlier groups, simulate the extended tree until its first request for a row of the next group, pausing just before that request. The final group runs until global completion. Queries to present-group rows are ordinary within-group probes. Queries to earlier groups are answered for free from their fixed raw values. Physical coordinate assignments and the virtual past are determined by the revealed groups, so each group uses a legitimate decision tree on kᵢ independent fresh rows. At the end, every current-group row has been touched. At most w=max(1,wₙ) of them are uncertified. Attach up to Q probes to each such row to generate valid outputs. Already certified rows need no charge even if the virtual program will query their hidden raw data in a later group. A full-feedback handoff supplies every current raw value to the *analysis* of the next group. This handoff only gives the block algorithm additional power.

Cache duplicate probes inside each group, including those in the attached scans. This costs at most Qkᵢ per group. The resulting block tree is exact and its duration dᵢ satisfies the pathwise inequalities

    0 ≤ dᵢ ≤ Qkᵢ,        Σᵢ dᵢ ≤ C + Q w m.

The group tree and its duration may depend arbitrarily on the full preceding group inputs. The left-to-right simulation reconstructs the virtual transcript from those full inputs; newly appended probes never change what the virtual program observes. In particular the original failure-to-certify event contains {Σdᵢ > floor(nt)+Qwm}.

## Conditional tilt and the asymptotic converse

For each integer k≥1 and each exact possibly interleaved k-row tree of duration d, the moment product theorem gives

    E_{pᵏ} exp(s d) ≥ (min_T Eₚ exp(s depth_T))ᵏ   (s≥0).

There is an input of depth at least kD: each finite one-job tree has some p-atom of depth at least D, so its moment is at least p_min exp(sD), and letting s grow in the tensor bound proves the assertion. Fix t<t'<D. For the block tree there exists a positive tilted law q with E_q[d]≥kt' and KL(q||pᵏ)≤kRseq(t'). Indeed if the nominal mean is already large enough take q=pᵏ. Otherwise the logarithmic-moment derivative rises continuously from that mean towards max d>kt'. At its crossing s>0, exponential tilting gives KL=s kt'−log E exp(s d)≤kRseq(t'). All choices are made separately for each finite block history.

Take these successive conditional laws as a joint path law L on the fresh stream. By the KL chain rule KL(L||pⁿ)≤nRseq(t'). Subtract the past-conditional mean from each dᵢ. These bounded martingale differences have total variance at most Q²Σkᵢ². Since the conditional means sum to at least nt', Chebyshev gives, for the event A={Σdᵢ > floor(nt)+Qwm},

    L(A) ≥ 1 − Q²Σkᵢ² / [n(t'−t)−Qwm]²

whenever the denominator before squaring is positive. Take m=floor(sqrt(n/w)) for sufficiently large n, so m→∞, wm=o(n), and Σkᵢ²≤n ceil(n/m)=o(n²). It follows uniformly over all capped solvers that L(A)=1−o(1). Binary data processing gives

    −log pⁿ(A) ≤ [KL(L||pⁿ)+log 2]/L(A).

This avoids a uniform bound on the likelihood ratio of an entire block. The chronological bijection preserves nominal product probability, and an original nominal transcript without a certificate has conditional probability at least p_min of an incorrect output, for every guess: choose one unresolved row and a compatible input invalidating its guessed label, then use the product posterior on the transcript rectangle. Thus actual error is at least p_min pⁿ(A). All constants are uniform in the private tape. Averaging tapes and sending t'↓t gives the converse. The function Rseq is a finite convex function below D by the p_min lower bound and is continuous there; it is zero near zero since D>0 forces a first query on all inputs. Conversely an exact one-row tree attaining each chosen moment, repeated independently and truncated at the hard cap, gives the exponential upper at width one. Approximate the sup over s to obtain the stated limit. The same converse works along any subsequence with wₙ/n→0, giving the Ω(n) consequence.

## Review and scope

The width parameter concerns concurrently unresolved probes across independent instances. A width-one policy may remember arbitrarily many completed rows and may use their information later. The standard query adaptivity hierarchy instead limits the number of rounds of batches of simultaneous queries. Gupta et al. show a benefit of preemption for expected reward in Markovian bandits. Their result has no exponential all-output completion criterion. Literature comparison is ongoing. The chronological simulation, conditional block tilts, and final width limit above are manuscript arguments. The exact physical moment tensor and the quantitative fair-bit gap have kernel proofs. [Canonne and Gur, CCC 2017](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2017.27) · [Gupta et al., FOCS 2011](https://arxiv.org/abs/1102.3749) · [Formal moment tensor](../proofs/QueryRiskMoment.lean) · [Formal exponential price gap](../proofs/QueryRiskMomentGap.lean)

Three additional kernels now cover the finite positive exponential tilt from an arbitrary lower bound on all moments, lower-tail concentration uniform across block alphabets and selectors, and entropy transfer to a nominal event under adaptive block laws. The concentration check uses the convex chord of the exponential on [0,1] and obtains an exponential bound in the number of blocks when their normalized means have fixed positive slack. The proof on paper needs only Chebyshev. The chronological grouping, including replay of old certified rows at block boundaries, is still a paper step. [Block tilt](../proofs/QueryBlockTilt.lean) · [Alphabet-uniform concentration](../proofs/QueryBlockConcentration.lean) · [Adaptive entropy data processing](../proofs/QueryBlockEntropy.lean)

There is now a finite physical result at arbitrary group size. The five-fair-bit block theorem considers any positive k and m, and any adaptive sequence of m exact k-row decision trees. The next tree may depend on every raw row in earlier groups. If its per-group cap is 5k, there is a constant ρ<1 independent of k,m and the choices such that its probability P of total work exceeding 3.89km is positive and (1−ρᵐ)(−log P)≤km log(100/57)+log 2. Thus growing groups do not recover the unrestricted reliability if the number of groups also grows. This is a kernel-checked endpoint on the ordinary physical block trees. The reduction from width-limited solvers to these block plans remains the distinct chronological paper argument. [Concrete physical block theorem](../proofs/QueryFairBlockGame.lean) · [Physical block tilts for an arbitrary row](../proofs/QueryBlockPhysical.lean) · [Uniform adaptive transfer](../proofs/QueryBlockGame.lean)
