# Finite-length error of the entropy formula

Fix a known positive law p on a finite alphabet of rows, finitely many exhaustive unit-cost binary probes, and a total output relation. Let π be the least raw atom, Q the number of probes, D the least worst-case exact one-row depth, and I the one-row relative-entropy program. Write e(n,b) for the least probability of any wrong output at integer hard cap b, allowing randomized arbitrary interleaving. For any η>0, uniformly for 0≤b/n≤D−η and n sufficiently large,

    (π/2) exp(−n I(b/n) − C√n) ≤ e(n,b) ≤ exp(−n I(b/n)).

The upper can be achieved in |X|−1 parallel rounds. C depends only on the fixed row problem and η. In particular the difference between the logarithmic finite error and the optimum of the one-row program is O(√n) throughout each such interval. A lower at cost O(√(n log n)) also follows from expected path entropy and an exponential work tail. The sharper O(√n) uses a second-moment bound on the actual log likelihood, uniform even for response probabilities approaching zero. [Entropy program](QUERY-ENTROPY-PROGRAM.md) · [Constant-round upper](QUERY-BATCHED-RELIABILITY.md)

## Two stopped martingale estimates

Fix an arbitrary deterministic algorithm. Pad an early stop with idle steps to horizon b. Let t=b/n, B=Q log(1/π), and take u=t+4(Q+1)√(b+1)/n≤D, which holds for all sufficiently large n in the stated interval. Choose an optimal one-row forcing tree at target u. Use its conditional responses on each informative probe and updated child history on that row. The robust remaining work can be taken between 0 and Q, and the remaining entropy between 0 and B by the canonical recursions. Set both potentials to zero at certified rows. If the solver probes a certified row, use the actual restricted nominal conditional response on the current residual and leave its potentials zero. For an uninformative test on an unresolved row use the forced answer with unchanged row potentials. Inactive padded steps use the same deterministic dummy symbol under both laws.

Under the tilted path law let W_j,K_j denote the sums of the remaining one-row work and entropy potentials, d_j the number of real probes spent, and L_j accumulated log(tilted response/nominal response). On tilted-positive paths these ratios are well defined. At every step the increments of A_j=d_j+W_j have nonnegative conditional mean and the increments of H_j=L_j+K_j have nonpositive conditional mean. Initial values satisfy A₀≥nu, H₀=n I(u) (or H₀≤n I(u) when using canonical costs). If all rows are certified at termination, A_b=d_b≤b. Increments of A have absolute value at most Q+1.

Every nominal answer having positive conditional mass has probability at least π: the current marginal is p restricted to a raw residual of mass at most one. For a binary distribution q the sum of q_y log² q_y is at most 8/e²≤2, using the scalar maximum of x log² x. Under q,
   
    E[(log(q_y/p_y))² | past] ≤ 4 + 2 log²(1/π).

The change in remaining entropy on a step has absolute value at most B. Therefore the conditional second moment of each H increment is at most V=8+4 log²(1/π)+2B². This reasoning uses only q-positive terms in the sum and applies to q varying with n or with the chosen local policy.

Subtract the predictable conditional drifts to center each of A and H. Martingale difference orthogonality bounds the two centered end variances by b(Q+1)² and bV. Chebyshev gives probability at most 1/16 that A_b≤b, since A₀−b≥4(Q+1)√(b+1). The probability that H_b>n I(u)+4√(V(b+1)) is also at most 1/16, since the drift is nonpositive. As K_b≥0, with tilted probability ≥7/8 the algorithm has an uncertified row and L_b≤n I(u)+4√(V(b+1)). On that joint event the original nominal probability measure dominates exp(−n I(u)−4√(V(b+1))) times the tilted measure. The constant 1/2 in the theorem leaves slack.

Because the nominal posterior on a deterministic transcript is a product of the restricted row laws, any chosen output on an uncertified row is wrong with conditional probability at least π. This compares **nominal probability of uncertification**, after the likelihood transfer, to nominal actual error. The tilted event itself need not have inaccurate guesses. The probability bound is uniform over fixed private tapes, so averaging applies to every randomized algorithm.

Finally 0≤I(x)≤B on [0,D], and convexity implies I(u)−I(t)≤(u−t)(I(D)−I(t))/(D−t)≤B(u−t)/η. Since b≤Qn, an explicit admissible constant for all n≥1 satisfying u≤D is

    C = 4√(Q+1) [B(Q+1)/η + √V].

The arbitrary-interleaving converse therefore uses the original deterministic capped tree directly: there is no need to extend it to exact completion or to require a positive lower bound on tilted branch masses. At b=0 choose idle horizon zero; the same argument applies when D>0. At b≥nD the task has an exact algorithm, and that endpoint is outside the displayed interval. The paper uses ordinary finite martingale variance orthogonality and the one-row entropy characterization. It asserts no universal sharpness of the square-root correction.

The finite variance orthogonality identity and Chebyshev bound for an arbitrary history-dependent stochastic plan have passed Lean, allowing zero response probabilities. The construction of the two compensated potentials from the entropy program and their application to an arbitrary physical decoder are presently paper-level. A separate local argument yields equality to sequential repetition near the mean and a sharp moderate-deviation constant. [Variance kernel](../proofs/QueryPathVariance.lean) · [Threshold and moderate deviations](QUERY-CRITICAL-WINDOW.md)
