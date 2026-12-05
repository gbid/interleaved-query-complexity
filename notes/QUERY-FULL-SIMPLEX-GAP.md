# A fixed exponential gap for the full simplex of iid query priors

A row takes one of four values. Two ordinary symbols have the same output. Each of the two exceptional symbols has its own output. A probe asks whether a given row equals a specified symbol. The solver must return every row's correct output. It may randomize privately, guess, stop early, and interleave its unit probes arbitrarily. At the hard cap floor(t n) with **t=9931/5000**, the normalized failure exponent is strictly larger for every separately known iid prior than for one common worst-input algorithm. Specifically, writing e for optimal physical error, we have

    inf_p liminf_n (−log e_known(p,n))/n ≥ 0.0489,
    limsup_n (−log e_worst(n))/n ≤ 0.048805.

The first bound is uniform even over length-dependent priors, and includes singular laws. The second follows from one fixed full-support distribution on *pairs* of rows repeated independently. In particular allowing a supremum instead of a maximum over all separately optimized iid error bases cannot restore equality. The earlier finite type-mixture theorem transfers the same strict asymptotic separation to the common-controller game restricted to iid adversaries, where there is still one algorithm for the whole family. [Common-iid and worst-word comparison](QUERY-EXCHANGE-SCOUT.md) · [Earlier finite gap](QUERY-FINITE-IID-GAP.md)

## Two physical policies suffice for every known iid law

Let p be the total exceptional mass, arbitrary in [0,1]. One policy tests the two ordinary symbols in uniformly randomized order, then one exceptional symbol if both miss. A second tests the two exceptional symbols in random order, stopping by depth two. The random order is independently redrawn on each row. These exact scanners have depth moments

    C(z,p)=(1−p)(z+z²)/2 + p z³,
    E(r,p)=p r/2 + (1−p/2)r².

The known-prior solver chooses one of the two policies for the whole scan and cuts it off at the deadline. The probability of a physical error is at most that of overflow. Put z=150536/100000, r=593348/100000, and w=386862/1000000. The better of the two Chernoff log-bounds is at most their weighted average, namely

    w log C(z,p) + (1−w) log E(r,p) − t [w log z+(1−w)log r].

The strict overflow is an integer depth greater than floor(nt) and hence greater than nt. Write C=a+bp, E=c+dp. Both are positive, b>0>d, and the concave displayed function has its maximum at p₀=−[wbc+(1−w)da]/(bd)∈(0,1), independently of n. Exact rational bounds on the logarithms give minus this maximum at least 0.0489230141. This bound applies without assumptions on the relative masses within either pair of symbols.

## A correlated two-row source and a finite changed-law certificate

Classify a symbol as ordinary (0) or exceptional (1). The joint probabilities of class pairs (00,01,10,11) are respectively 6919,1381,1381,319 divided by 10000. Within each class pair the two raw labels are independently uniform in their two-element classes. Repeat these pairs independently. The least joint raw atom is 319/40000. Each pair is symmetric in its positions and in each row's two ordinary and two exceptional labels. A local transcript restricts each physical row to a subset. Its compact state records the counts of remaining ordinary and exceptional labels in each row and sorts the two count pairs. A row is already certified iff it has no exceptional labels or only one possible symbol. A strict split tests one of its possible labels. The number of root weight units of a count state (c,e),(d,f) is

    6919 c d + 1381 (c f+e d) + 319 e f.

The actual nominal probability of a yes branch is its weight divided by the current weight, even for an adaptive interleaved probe. Each sorted canonical action denotes a choice of one row and a possible class in it. When rows have identical count pairs, either physical row gives the same sorted successors and nominal probabilities. The identity of the label inside a class has no effect on the count transitions. A probe of a ruled-out symbol has a deterministic result. A probe of a certified common row may still reveal which ordinary label it was, but this identity is conditionally independent of the other row and of all other blocks. Its outcome is sampled nominally and the certificate node can stay put, treating that row as settled thereafter. This also covers a known exceptional singleton and repeated queries.

The certificate assigns a node to each active pair, initially node 52 for every pair. Each node with the same physical counts can carry different data according to previous tilt selections. Every available canonical action lists a strictly positive rational tilted yes probability q and indices of its two successor nodes. For a terminal node take W=K=0. For every other node recurse with

    W = min_actions [1+q W_yes+(1−q)W_no],
    K = max_actions [KL(Ber(q)||Ber(q_nom))+q K_yes+(1−q)K_no].

The inequalities stay valid when W is rounded down and K up. A 3.1 KB certificate has **53 nodes and 109 actions**. The elementary rational checker enumerates all canonical actions from each node, verifies its two sorted successor states and checks both bounds. At the root it obtains

    W ≥ 3.9724515253 > 2t,
    K ≤ 0.0976031352 < 0.09761.

Every logarithm in both parts is bounded with rational operations only. The checker reduces arguments to [1,2], uses 12 positive terms of the atanh series for log, and bounds the remaining tail by its first numerator divided by the geometric-tail denominator. The numerical search that discovered the probabilities is unnecessary for verification. [Finite witness](../checks/full_simplex_tilt.json) · [Exact verifier](../checks/check_full_simplex.py)

## Transfer to every physical algorithm

Fix a tape of any capped solver on 2m rows. Halt as soon as every row certifies, or append exact deterministic scans of all unfinished rows when the original solver stops. The resulting completion time N is bounded by an absolute constant times m. Change the outcome law one probe at a time according to the node transition for the pair being queried. Use nominal conditional probabilities on irrelevant probes. Product independence across pairs ensures the nominal conditional laws are exactly the local conditional laws above, even with arbitrary switching. The tilted path law need not be a fixed iid source.

Under this changed path law, probes spent plus total remaining W is a submartingale initially at least mW_root. Total log likelihood of tilted over nominal paths plus total remaining K is a supermartingale initially at most mK_root. All increments are bounded independently of m because the witness and outcome alphabets are finite and all listed transitions are strictly positive. Pad after completion with zero increments to a deterministic horizon. Both residuals vanish. Azuma and a union bound give changed-law probability 1−exp(−Ω(m)) of N>floor(2mt) and log likelihood≤m(K_root+δ), for any fixed δ>0. Returning to the original pair law gives probability at least (1−o(1))exp(−m(K_root+δ)) that the original algorithm failed to certify.

On a nominal transcript without a certificate, a given output vector is wrong on at least one permissible raw pair in an unresolved block. Its conditional probability is at least the least root atom by transcript factorization and normalization on each block. This multiplies the preceding probability by the constant 319/40000. The bound is uniform over tapes. For an odd extra row fix and reveal its raw value, skip its probes, and allow the same full floor(t(2m+1)) cap for the retained rows. The constant extra budget does not affect the positive linear slack m(W_root−2t). This proves the claimed worst-input bound along all lengths. The general known-prior reliability formula gave a way to discover the certificate. The finite proof here requires none of its envelope or strong limit statements. [Adaptive change of measure](../proofs/QueryLocalCooling.lean) · [Discovery formula](QUERY-RELIABILITY-FORMULA.md)

## Priority and checking scope

Earlier query direct-product theorems address exponentially small *success* at limited resources. Sundaresan permits whole-source-word guesses under a class of priors. Controlled sensing tests a fixed global hypothesis. None of these source comparisons provides this exponential exchange failure in all-output finite decision-tree reliability. Historical novelty has not been established. The exact numerical certificate above and the uniform physical reduction are separately checkable. Local compensated martingale control and action-dependent change of measure already have an abstract Lean theorem. The concrete certificate kernel and its physical instantiation are tracked separately in the status. [Drucker](https://arxiv.org/abs/1005.0644) · [Sundaresan](https://arxiv.org/abs/cs/0603064) · [Controlled sensing](https://arxiv.org/abs/1205.0858)

A nonauthor reviewed the physical lower and both one-row scans, and independently enumerated 642 raw-subset transitions on all sixteen joint raw symbols. Lean now checks the true logarithm inequalities using a separate fixed-point repeated-squaring certificate, all 53 nodes and 109 actions, the numerical root margins, both real-valued local potential bounds, the scanner truth and depth laws, and the structural reductions on every raw subset. The arbitrary-policy adaptive change of measure is checked in a reusable finite-plan model. [Nonauthor review](FULL-SIMPLEX-QUERY-REVIEW.md) · [Outward log kernel](../proofs/QueryRationalLog.lean) · [Finite data](../proofs/QueryPairData.lean) · [Actual work, entropy and uniform price inequalities](../proofs/QueryPairBounds.lean) · [Raw subsets and probes](../proofs/QueryPairPhysical.lean)

Ben-David and Blais's randomized direct-product theorem controls exponentially small success and tensorizes discounted success. Fixed-budget best-arm identification estimates one best arm from repeated draws. Shrader and Permuter's fixed-channel feedback theorem concerns capacity; Mahajan and Tatikonda study a compound-channel error-exponent region with message feedback. In particular these channels do not model independent raw labels with a physical all-copy certificate at a deterministic sum of unit probes. I have found no direct subsumption in these primary materials; the source audit is scoped rather than a priority guarantee. [Ben-David and Blais](https://arxiv.org/abs/2512.08268) · [Fixed-budget best-arm identification](https://proceedings.neurips.cc/paper_files/paper/2023/hash/364d565b4b726c607aa40e1632045873-Abstract-Conference.html) · [Shrader and Permuter](https://arxiv.org/abs/0711.0705) · [Mahajan and Tatikonda](https://adityam.github.io/files/projects/compound-channel/journal/compound.pdf)

The known-prior half now has an end-to-end Lean theorem. For every normalized prior on the four raw symbols, including singular priors, and every copy count n, it constructs a deterministic physical decision tree of depth at most floor(9931 n/5000) on every raw word and iid error at most exp(−489 n/10000). Selecting a single label order with at most the randomized scanner's moment removes the private coins on this side. [Operational known-prior theorem](../proofs/QueryPairKnown.lean)

Shaltiel's earlier separation concerns strong direct-product assertions for an assumed one-copy hardness and obtains positive results under a fair allocation restriction. Its resource comparison and fairness condition differ from the unrestricted all-priors reliability exchange here. [Shaltiel's original report](https://eccc.weizmann.ac.il/eccc-reports/2001/TR01-009/index.html)

There is also a finite Bellman converse avoiding optional stopping. For remaining cap b, aggregate residual work W and entropy K, and likelihood threshold L, use

    exp(−L)[1−exp(−a(W−(1+δ)b))−exp(−λ(L−K−δb))].

At a probe pass L−log(q/p) to the child. Multiplying its bound by the nominal probability p changes the prefactor to q exp(−L). The two bad terms propagate by the local exponential moment estimates obtained at common small positive a,λ from the 109 strict-slack drift bounds. At a certified stopping state W=0, and otherwise the displayed quantity is at most one. Lean proves the binary or finite-outcome summation, existence of common prices, and induction for the physical certification Bellman value conditional on local transition linkage. [Bellman lower](../proofs/QueryPairBellman.lean) · [Local moment prices](../proofs/QueryPairMoment.lean) · [Physical Bellman induction](../proofs/QueryPairBellmanPhysical.lean)

## End-to-end physical theorem

Lean now proves both finite guarantees on the identical four-symbol word model. For every iid law p, including singular laws, and every n there is a deterministic tree with the stated worst-path cap and Bayes error at most exp(−0.0489n). There is also one N such that for every n≥N and every private-coin capped lottery over arbitrary physical decision trees, a raw word of length n forces actual output error at least (319/80000)exp(−0.048805n). The proof includes odd lengths, arbitrary interleavings, early stopping and guessing. The two sides can therefore be compared even with a length-dependent known prior. The compound/worst equivalence uses the separately established polynomial type-mixture comparison. The theorem permits arbitrary real coin weights on a finite set of trees; any private random tape in this finite hard-capped game induces such a lottery by grouping equivalent capped policies. [Joint Lean endpoint](../proofs/QueryPairWords.lean) · [Pair law for every capped deterministic tree](../proofs/QueryPairGap.lean) · [Finite private lotteries](../proofs/QueryPairLottery.lean) · [Uniform asymptotic threshold](../proofs/QueryPairLimit.lean) · [Type mixture](QUERY-IID-NONATTAINMENT.md)
