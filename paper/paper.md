# The Reliability of Interleaved Queries under a Hard Budget

**Abstract.** We consider a scheduler that receives $n$ independent instances of a finite decision problem. A unit probe reveals one binary answer on a chosen instance. The scheduler may revisit partially examined instances and must answer every instance within a common budget. For a known positive input law and a budget of $\lfloor nt\rfloor$ below worst-case exact depth, we identify the exponential rate of joint failure with the minimum of a finite relative-entropy program on the history tree of a single instance. At the mean exact cost the exponent alone does not determine success. For a total Boolean function of five fair bits we give an example in which the optimal all-correct probability increases from $52.51\%$ to $64.02\%$ when the scheduler can interleave probes freely. We explain how the first result is verified in Lean and which steps of the second use a mathematical limit argument.

## Introduction

Suppose a set of records must be classified by a deadline. An inexpensive first test can resolve some records immediately. A hard record might then have two equally fast strategies on average. One always takes three further tests; the other takes either two or four. Which strategy should the scheduler choose? If it knows how many records remain hard, three tests each might already fit. When the conservative plan exceeds the remaining budget, the higher-variance plan offers a chance of meeting the deadline.

This situation persists when every record is independent, its distribution is known exactly, and there is no switching cost. A bound on the expected number of probes does not determine the probability of finishing before a fixed deadline. We ask for that probability under schedules whose next probe can depend on the entire observed transcript.

**Previous work.** Ben-David and Blais [1] develop discounted scores and direct-product theorems for randomized query complexity. Suruga [2] studies the amortized cost of answering many queries, including an exact identity for expected randomized cost. Our principal quantity is the probability of an erroneous output vector under a deterministic cap on total work. The entropy program below must enforce its constraints after *every* possible first test. Near the mean, the serial comparison also uses controlled-variance limit theory of the kind studied by Chen, Epstein and Zhang [3].

## Histories and certificates

Let $X$ be a finite set with positive law $p$. Each row has an independent input from $p$. A finite family of deterministic binary probes suffices to obtain a valid output on every row. We allow a relation: several outputs can be valid on the same input. A history certifies an output when one output is valid for all inputs still consistent with its answers. Discard tests that are constant on the current history and stop unfolding a history once it certifies an output. Let $D$ be the minimum worst-case depth of an exact one-row tree. Write $e_n(t)$ for the minimum probability that at least one of the $n$ reported answers is invalid, with at most $\lfloor nt\rfloor$ probes on every execution path. A scheduler may stop and guess.

Conditional on a fixed deterministic transcript, the set of compatible words is a product of one-row sets. Adaptation changes which tests have been asked, but on a fixed path those tests and their answers have all been specified. The posterior therefore factors. If a row has not certified an output, any guess fails on that row with conditional probability at least $p_{\min}=\min_x p(x)$. This constant-factor comparison between certification and error survives averaging over private random choices. It allows us to work with certification when computing exponential rates.

## A one-row convex program

Unfold all informative one-row tests into a history tree. For each node $h$ introduce nonnegative variables $(r_h,w_h,c_h)$ for reach, guaranteed work and entropy cost. Write $p_{hab}$ for the conditional probability of outcome $b$ under test $a$ at $h$. Set $r_{\emptyset}=1$ and require $w_{\emptyset}\ge t$. At a terminal history set $w_h=c_h=0$. At every nonterminal node impose, for **each** available test $a$,
$$
\sum_b r_{hab}=r_h,\qquad
w_h\le r_h+\sum_b w_{hab},\qquad
c_h\ge\sum_b\left[r_{hab}\log\frac{r_{hab}}{r_hp_{hab}}+c_{hab}\right].
$$
The sum runs over feasible outcomes and a zero numerator contributes zero. Minimize $c_{\emptyset}$ and call the value $I(t)$. Separate copies of later histories are kept when different earlier actions lead to the same residual input set. Summing reach across different choices of $a$ would give an adversary control over the scheduler's actions and change the program.

**Theorem 1.** For $0\le t<D$,
$$ \lim_{n\to\infty}-\frac1n\log e_n(t)=I(t). $$
The minimum is attained. The program size depends on the unfolded one-row table and is independent of $n$. At $D$ an exact physical scheduler can solve every row, so the probabilistic statement has a separate zero-error endpoint.

### Why every scheduler must sometimes fail

At a node of positive reach let $q_b=r_{hab}/r_h$. After dividing through by $r_h$, the work inequality says that the probe plus expected residual work is at least the current work potential. The entropy inequality pays the relative entropy of using $q$ instead of the nominal law and still covers future costs. These two inequalities hold whatever test the scheduler chooses. In particular they hold when tests on different rows are interleaved.

Take an optimal response system for a slightly larger work target $t'>t$. Run the scheduler against these modified responses, then complete every uncertified row exactly. The number of probes spent plus total residual work is a submartingale initially at least $nt'$. Its increments are bounded independently of $n$, since each one-row history has bounded depth. Completion within $\lfloor nt\rfloor$ has probability tending to zero under the modified law. Its total relative entropy with respect to the nominal law is at most $nI(t')$, by the chain rule and the entropy inequalities. Applying the binary relative-entropy inequality to the event of an uncertified row transfers a lower bound of $\exp[-nI(t')-o(n)]$ to the nominal law. The least-atom comparison transfers this to actual error. Finally $I$ is finite and convex on $[0,D]$ and is continuous from the right at $t<D$. Sending $t'$ down to $t$ gives the converse.

### How the scheduler attains the exponent

For each residual history let $I_h$ denote its local optimal cost and introduce a nonnegative price $s$ for work. Its convex conjugate is $\psi_h(s)=\sup_x(sx-I_h(x))$. At a certified residual $\psi_h=0$. For a forced first probe $a$, the Gibbs variational identity gives the price
$$ s+\log\sum_b p_{hab}\exp\psi_{hab}(s). $$
At a free choice of first probe, $\psi_h$ is the greatest closed convex minorant of the minimum of these prices. Indeed the primal constraints for the available tests have separate descendants, so their intersection takes the maximum of the required entropy costs; conjugating this maximum gives exactly the minorant. Compactness of the response simplices and continuity of relative entropy against a positive nominal law give attainment in the primal.

For a configuration of residual rows and $B$ probes left, use the potential
$$ W=\inf_{s\ge0}\exp\left(\sum_i\psi_{h_i}(s)-sB\right). $$
If $B$ suffices for exact completion, finish. Otherwise the price objective grows at infinity. At its leftmost minimizer there is an unfinished row whose minorant touches its action minimum. At zero all rows touch. At a positive minimizer, if all unfinished rows missed their obstacles, all their minorants would be affine on a common neighborhood. An affine function with an interior minimum is constant there, contradicting the choice of the leftmost minimizer. Ask a minimizing test on a touching row. Holding the price fixed gives the one-step multiplicative identity; optimizing the price after observing the result can only decrease the potential. At budget zero any unfinished configuration has potential one. Exact completion incurs no loss. Induction therefore bounds the probability of failure by the initial potential. Conjugacy at the root supplies the matching exponent. The finite-grid construction in the repository implements the same scheduling argument without optimizing over a continuum in an execution step.

## A gap at the mean budget

Consider five independent fair bits $(h,a,b,c,d)$. If $h=0$ the output is zero. Otherwise the parity of $a,b$ selects either $c$ or $d$. Probing $h$ first is uniquely mean-optimal. Given $h=1$, probing the address and then the selected data bit takes exactly three more probes. Alternatively, read $c,d$ first. Equal values resolve the output in two probes. Unequal values require both address bits, for a total of four. Either rule costs three on average.

The minimum expected cost on a fresh row is thus $5/2$. Among mean-optimal trees its variance ranges from $9/4$ to $11/4$. The first contribution comes from the fair tag deciding whether three further probes are needed on average; the risky continuation adds $1/2$ to the unconditional variance. Checking all five possible initial probes gives cost $3$ for each forced choice other than $h$.

**Theorem 2.** At budget $\lfloor5n/2\rfloor$, the limiting all-correct probabilities are
$$
\frac{\sqrt{11}}{3+\sqrt{11}}\quad\text{for serial processing},\qquad
\frac12+\frac{1}{\pi}\arctan\frac{\sqrt2}{3}\quad\text{for unrestricted interleaving}.
$$
The serial limit also holds when the number of touched, unfinished rows is $o(n)$.

To see where the second expression comes from, first read all tags. If safe completion fits, finish safely. Otherwise use risky continuations until their accumulated savings cover the shortfall, then switch to safe continuations. The tag fluctuation is asymptotically $(3/2)G$, with $G$ standard normal. Reflection of the risky continuation walk contributes an independent $-|G'|/\sqrt2$ to the optimal centered cost. Rotational symmetry of $(G,G')$ gives the displayed probability. The converse bounds the time available to this walk on every schedule; the accompanying tagged-limit proof includes adaptive probes, early answers and guesses. In serial processing the limiting controlled-variance curve at zero is $H/(L+H)$ for extremal standard deviations $L=3/2$ and $H=\sqrt{11}/2$. At target success $60\%$, the two curves lie on different sides of zero: interleaving saves order $\sqrt n$ probes and serial processing needs order $\sqrt n$ probes above the mean.

## How hard is a known independent input law?

There are two distinct optimization questions. One can tell the scheduler the row law and then ask which iid law makes its optimized error largest. Alternatively one can choose a single randomized scheduler and ask on which length-$n$ word its error is largest. An equality between the two exponential rates would give a one-row description of worst-case reliability. The following finite model gives a strict separation.

Take four symbols, of which two have the same ordinary output and the other two have distinct exceptional outputs. A probe asks whether a row equals a specified symbol. Fix $t=9931/5000$. For every known iid row law and every $n$ there is a scheduler with failure probability at most $\exp(-0.0489n)$. For every randomized scheduler and all sufficiently large $n$, there exists an input word on which its failure probability is at least $(319/80000)\exp(-0.048805n)$.

To understand the upper bound, let $p$ be the total probability of the two exceptional symbols. One exact tree tests the two ordinary symbols in random order and tests a third symbol only if both probes miss. Its depth generating function is $(1-p)(z+z^2)/2+pz^3$. Another tests the exceptional symbols first; its generating function is $pz/2+(1-p/2)z^2$. Knowing $p$ allows the scheduler to choose a tree before it starts. Applying exponential tail bounds to the independent row costs gives the uniform upper exponent. For the lower bound one can repeat independent *pairs* of weakly correlated rows. A finite response certificate on a pair forces slightly more than $2t$ expected work under a change of measure while charging less than $2(0.048805)$ in relative entropy. The work and entropy argument of Theorem 1 applies to arbitrary schedules on these pairs. The [pair certificate](https://github.com/gbid/interleaved-query-complexity/blob/main/notes/QUERY-FULL-SIMPLEX-GAP.md) gives the rational bounds and the reduction to a worst input. The [Lean theorem](https://github.com/gbid/interleaved-query-complexity/blob/main/proofs/QueryPairWords.lean) treats private randomness, early stopping and odd as well as even input lengths.

An iid law can therefore be genuinely easier once the scheduler is told which law it faces. In contrast, the benefit in Theorem 2 occurs even when the law is the same known fair distribution for both schedulers. In that case the extra information is obtained by probing other rows before committing to the continuation on a hard row.

## Scope of verification

Lean proves Theorem 1 on the physical finite query model, including the continuous price dual. For Theorem 2 it checks the one-row decision and variance calculations and supporting scheduler inequalities. The adaptive Gaussian passage is a mathematical proof. Numerical evaluation of the two expressions gives $0.52506281$ and $0.64021890$. The repository also contains the all-width curve, the separation of worst inputs from separately optimized known iid laws, and the associated machine-checkable certificates. The results, formalizations and internal proof reviews were developed with generative AI assistance.

## References

1. Shalev Ben-David and Eric Blais. [Direct Product Theorems for Randomized Query Complexity](https://arxiv.org/abs/2512.08268), 2025.
2. Daiki Suruga. [Zero-error expectation equals amortized query complexity](https://arxiv.org/abs/2608.04152), 2026.
3. Zengjing Chen, Larry G. Epstein and Guodong Zhang. [A Central Limit Theorem, Loss Aversion and Multi-Armed Bandits](https://arxiv.org/abs/2106.05472), 2022.

## Appendix A. Finite scheduling rule

The following version of the price-contact schedule makes the decision at an intermediate transcript explicit.

1. For each unfinished row, record its local history $h_i$. Compute $D_i$, the least worst-case number of probes that still resolve row $i$.
2. If the remaining budget $B$ covers $\sum_i D_i$, finish all rows by exact trees. If $B=0$ and some row is unfinished, output the best available guesses.
3. Otherwise find the least minimizer $s$ of $\sum_i\psi_{h_i}(s)-sB$. Pick a row $j$ and an informative test $a$ for which its price equals $\psi_{h_j}(s)$.
4. Ask $a$ on row $j$, update its local history, and repeat with $B-1$ probes.

For the third step existence of a finite minimizer follows from $\psi_{h_i}(s)\ge sD_i-I_{h_i}(D_i)$. If $p_b$ is the law of the chosen answer and $\psi_{jb}$ is the child price, contact means $\sum_b p_b e^{\psi_{jb}(s)}=e^{\psi_{h_j}(s)-s}$. The unit decrease of the budget exactly cancels the last factor. At the original root $W\le\exp[-n I(\lfloor nt\rfloor/n)]$. When $t<D$, continuity gives the desired exponent upon taking $n$ to infinity. This argument also explains why using a different one-row exponential-moment optimizer in every row at a fixed price need not be optimal: a probe changes both the remaining budget and the set of residual actions where contact is possible.

**Supplementary proofs.** The [entropy derivation](https://github.com/gbid/interleaved-query-complexity/blob/main/notes/QUERY-ENTROPY-GRID-REVERSE.md) treats the compact price grids and the pathwise cap. The [tagged scheduling argument](https://github.com/gbid/interleaved-query-complexity/blob/main/notes/QUERY-TAGGED-GAUSSIAN.md) proves the matching Gaussian upper bound in Theorem 2. The [width analysis](https://github.com/gbid/interleaved-query-complexity/blob/main/notes/QUERY-WIDTH-FRONTIER.md) gives the comparison to sublinear width and the extension to hard intermediate width caps.
