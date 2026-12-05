# Sublinear concurrent width has exactly the serial Gaussian transition

Fix any positive law on a finite exhaustive binary query problem, with minimum mean cost A strictly below minimum worst-case depth D. Let l,h be the smallest and largest one-row standard deviations among exact minimum-mean trees, and F the explicitly given serial central-limit curve. Suppose 1≤w_n=o(n). At b_n=nA+c√n+o(√n), the best all-output success over arbitrary randomized solvers that at all times have at most w_n touched-but-uncertified rows converges to F(c). In particular the five-symbol tag-first advantage at cap 2n requires a linear worst-path number of simultaneously open rows. A cost penalty O(w_n) for artificially closing outstanding rows after each group would only prove a much more restricted central limit. The calculation below carries the remaining-work martingale through group boundaries and charges only its variance. [Serial transition and five-symbol separation](QUERY-CENTRAL-INTERLEAVING.md) · [Earlier width theorem at fixed rates](QUERY-INTERLEAVING-WIDTH.md)

## Reduce guesses and excessive expected-cost regret

Remove uninformative probes, whose answers are determined by the current residual. Once a row has a certified output one can fix such an output, and simulate any further desired tests of that row from a fresh independent pseudo-input drawn from its current conditional law. The product posterior on the transcript preserves the joint law of all other responses; the fixed output can only improve success. This permits analysis of policies that only query informative unresolved rows, with independent private randomness. Then each row can be queried at most Q times, where Q is the one-row number of probes.

At its stop, if a capped policy has m or more uncertified rows, the nominal conditional probability of jointly correct guesses is at most (1−π)^m by the product posterior, where π>0 is the least raw atom. With fewer unfinished rows its exact completion by scanning the remaining rows costs at most Qm additional probes. Finish existing opened rows first and start only one fresh row at a time afterward; this preserves width max(w_n,1). Thus the original success is at most the exact completion probability at b_n+Qm plus (1−π)^m. Choose m growing logarithmically and fix the independent tape for the exact-tree upper.

For each residual U put a(U) equal to its least expected remaining exact cost, zero on certified residuals. Write δ(U,q)=1+E a(U')−a(U)≥0 for an informative test's regret and ξ=1+a(U')−a(U)−δ(U,q). These centered increments form a martingale difference sequence bounded by 2(Q+1). For the exact completion time N, summing over the n rows gives

    N=nA+M+Σδ,       M=Σξ.

There is a positive minimum γ of the strictly positive regret values when any exist. A path with N≤b_n+Qm and at least B=⌈n^(2/3)⌉ positive-regret probes has M≤O(√n)−γB. Bounded difference variance over ≤Qn probes makes its probability O(n/B²)=o(1) uniformly over trees. Modify the policy immediately once B positive-regret probes have been executed to finish by optimal probes with no more regret, respecting the width cap as above. The original upper now needs only the law of M for policies with at most B positive-regret probes on every path: outside the discarded event its capped-completion probability is bounded by the modified policy's probability M≤b_n+Qm−nA. If every action is optimal, take the bad-probe count identically zero.

## The two variance potentials along a group of completions

Let G(U,q)=E ξ². Set V₋,V₊ to zero on certified residuals. On each unresolved residual take the minimum or maximum, respectively, over zero-regret tests of G(U,q)+E V₋(U') or G(U,q)+E V₊(U'). Conditional variance for an exact tree with zero regret everywhere composes by precisely this recursion. Every reachable branch of a mean-optimal tree must have zero regret by full support. Thus V₋(X)=l² and V₊(X)=h². Both potentials and G are bounded by constants of the fixed problem. For arbitrary tests the corresponding two one-sided variance inequalities can fail by at most C times the indicator of positive regret.

Index stages by successive groups of k=⌈√(n(w_n+1))⌉ completed rows with the final group of length k'≤k. The start and end of each stage are stopping times. Given j rows complete, for either potential the sum over all rows is (n−j)V(X)+O(w_n), uniformly on every path, since at most w_n outstanding rows differ from fresh or certified ones. During a group of r≤k completions there are at most r+w_n distinct rows queried: each is complete by the end of the group or still counted among its opened rows. There are thus ≤Q(r+w_n) real probes in a stage.

Let Z denote its martingale increment, and J its number of positive-regret tests. Conditional on the starting history,

    E Z=0,
    r l²−C(w_n+E J) ≤ E Z² ≤ r h²+C(w_n+E J),
    E|Z|³ ≤ C(r+w_n)^(3/2).

The second moment equals the expected sum of G by finite martingale orthogonality; telescope the respective V inequalities and use the two boundary estimates. For the third moment, pad to Q(r+w_n) with zero increments and integrate the two-sided bounded-difference Azuma bound. All three estimates hold even at the last group and with a random starting configuration.

## Controlled diffusion upper on the completion clock

For the twice spatially differentiable digital payoff F(t,x) from the serial theorem, keep t≥ε>0 throughout the calculation. Taylor expand X↦F(t−r/n,X) around the present margin x, with increment −Z/√n. Its leading variance term is at most (r/2n)max_{l²≤v≤h²}v F_xx(t,x) plus O_ε((w_n+E J)/n). This cancels the −(r/n)F_t(t,x) term. Uniform Lipschitz estimates and the third moment give a remaining stage error O_ε(((k+w_n)/n)^(3/2)+(k/n)²). Summing over the at most ⌈n/k⌉ groups bounds the total positive error by

    O_ε(w_n/k + B/n + √(k/n) + k/n),

which goes to zero for every w_n=o(n). The lower majorization of the indicator is unnecessary for this upper: the terminal indicator is bounded above by F(ε,x+ε^(1/4))/F(ε,ε^(1/4)). The normalized budget shift Qm/√n vanishes. Send n→∞ then ε↓0 to obtain limsup≤F(c). The ordinary serial feedback strategies witnessing the matching liminf have width one. The argument is uniform over private tapes and therefore extends to private lotteries.

The full completion-clock transfer and diffusion limit are manuscript statements awaiting independent review. The adaptive finite-horizon martingale variance identity is kernel checked. The fixed-rate width proof uses different group estimates and its separate verification scope is recorded in its note. [Variance kernel](../proofs/QueryPathVariance.lean)

The completion-count grouping, removal of regret and both variance bounds passed independent mathematical review. [Nonauthor report](CENTRAL-WIDTH-REVIEW.md)
