# The full fixed-distribution success exponent

Fix a nonempty finite total query relation, an input distribution μ, a fixed t≥0, and let Pₙ(t) be the largest probability of computing all answers on iid μ inputs with worst-case budget ⌊nt⌋. Shutdown at the budget identifies this optimum with the supremum of joint success-and-budget probabilities for unrestricted adaptive trees. Randomization cannot improve the distributional optimum.

For the root value V(λ)=max_T E[1{correct}exp(−λd)] of the finite single-copy catalogue, put

    B(t) = inf_{λ≥0} exp(λt) V(λ).

There exist positive constants c and D depending only on the fixed single-copy model, μ and t such that for every n≥1

    c (n+1)^(−D) B(t)^n ≤ Pₙ(t) ≤ B(t)^n.

In particular the exact exponent is −log B(t). Adaptive interleaving across blocks gives at most a polynomial advantage over an iid mixture of at most two single-copy policies followed by a budget cutoff. The inequalities include rates above the zero-error threshold, where B(t)=1. In that case the polynomial lower can also be improved to convergence to one for strictly supercritical t from the independent exact policy and concentration.

## Lower bound

For t=0 every queried path already exceeds budget. Guessing one output vector has success probability at most αⁿ, where α is the greatest single-copy constant-answer success. Choose coordinatewise best guesses to attain equality. As λ→∞, V(λ)→α because every tree querying at its root has minimum depth one, proving B(0)=α.

Suppose t>0. The best constant answer succeeds with α>0, so exp(λt)V(λ)→∞, and the continuous finite maximum attains its minimum at a finite λ*. If λ*=0, choose an exact tree with mean depth L(μ), which is ≤t by the one-sided derivative calculation. Use this same tree for every block. For an interior minimum, write each active policy's tilted slope as t−Ẽ[d] after dividing by its positive common value exp(λ*t)V(λ*). The left derivative of a finite maximum of differentiable functions is the minimum active slope, while the right derivative is the maximum. They bracket zero. Select at most two active policies whose tilted means bracket t. Choose the ordinary mixture weights so their means average to t. All active discounted normalizers are equal, hence the same weights occur after tilting. The selected randomized single-copy policy has correct-depth masses a_d=Pr[correct,d], normalizer V(λ*) and normalized tilted law

    p_d = a_d exp(−λ*d) / V(λ*).

At λ*=0 the tilted mean is ≤t. At an interior optimizer it equals t.

Write d₀ for the smallest atom with p_d>0 and let d_max be the maximum possible depth. Take ⌊np_d⌋ copies of each atom d>d₀ and all remaining copies of d₀. These counts give an empirical distribution q with total depth ≤nE_p[d]≤nt and total depth ≥nE_p[d]−d_max(d_max+1). For each atom, |q_d−p_d|≤(d_max+1)/n. With the fixed positive atom minimum, nD(q||p) is bounded uniformly in n, for instance by D(q||p)≤∑(q−p)²/p. The elementary multinomial type lower bound gives this one type probability at least (n+1)^(−d_max−1) exp(−nD(q||p)) under iid p. Undo the tilt. Under the physical iid policy runs the same valid type has mass equal to its tilted probability times V(λ*)ⁿ exp(λ* Σd). When λ*>0 its sum is nt−O(1); when λ*=0 that distinction disappears. Every path counted fits the physical budget. This proves the lower bound. The upper is immediate from discounted tensorization and Markov's inequality.

For primary background, Ben-David and Blais establish the original Boolean discounted-score tensorization and use active mixtures for their single-copy equivalence result. Their direct product theorems characterize worst-input measures up to constants. Suruga's later parallel-repetition strong converse treats two-party communication and zero-error information cost. The decision-tree information paper measures amortized logarithmic tree size. Targeted searches did not locate the fixed-budget iid query exponent above. [Ben-David–Blais, Lemma 5 and Proposition 28](https://arxiv.org/html/2512.08268v1) · [Suruga, communication](https://arxiv.org/html/2611.01339v1) · [Decision-tree information complexity](https://arxiv.org/html/2609.12164v1)

The discounted upper bound and the location of the zero-error threshold have kernel checks. The matching polynomial-loss lower above presently has manuscript status. A full fixed-composition or adversarial-input exponent would require an additional argument.

The nonauthor review confirmed the tilt, equal normalizers, type rounding, degree-zero boundary and λ=0 boundary. A shorter type bound dispenses with entropy: for each d write g_d(k)=(np_d)^k/k!. Its maximum lies at ⌊np_d⌋. The selected type maximizes every g_d except possibly d₀, whose count is increased by at most d_max+1; those increases lose only a constant factor since np_{d₀}≥p_{d₀}>0 and each adjacent ratio is np_{d₀}/(k+1). The multinomial type probabilities have the same common multiplier n!/nⁿ times ∏g_d, and at most (n+1)^(d_max+1) types sum to one. Thus the selected type has probability at least a constant times that inverse polynomial. [Independent review](QUERY-AMORTIZATION-REVIEW.md)

QueryRound.rounded_type and QueryTypePaths.iid_tilted_lower now verify both the probability of the physical rounded depth class and the inverse tilt, with an explicit finite power loss. QueryExponentPrograms.realize_atoms verifies the link from finite seed-input atoms to execution and truncation of physical adaptive query trees. QueryEnvelope.minimizing_discount verifies existence of an optimizing nonnegative price and the two active slopes at positive budgets, including the zero-price case. The combined ordinary physical exponent endpoint is being assembled.

**13:36 UTC actual optimization theorem.** QueryDiscount.exact_exponent now kernel checks the two-sided polynomial-prefactor formula, for all t≥0, over the true optimal success probability of capped adaptive decision trees, including arbitrary total finite relations, all finite input laws with zero atoms allowed, and genuinely optimal nonnegative discount. QueryDiscount.zero_budget separately checks exact equality at t=0. The final statement has only input normalization, relation totality and nonnegative budget as mathematical hypotheses. Its adaptive upper is exact at exponential scale and its lower compiles at most two single-copy policies into repeated physical capped programs. The method of types, active slopes, optimizing discount and independent-code physical execution are all internal Lean proofs. [Actual optimized theorem](../proofs/QueryExponent.lean) · [Operational optimum and two-policy proof](../proofs/QueryExponentBounds.lean) · [Independent note](QUERY-AMORTIZATION-REVIEW.md)

The expanded clean build compiled 24 modules serially in a fresh private object directory, printed 33 standard-axiom reports and 58 linter/deprecation warnings, and finished with zero errors and zero placeholder axioms. The further adversarial-input exponent has a separate research note and verification status. Complete build · [Adversarial extension](QUERY-ADVERSARIAL-EXPONENT.md)

QueryDiscount.reliability additionally proves convergence of the normalized ordinary real logarithm of the physical optimal success probability to the logarithm of the minimum envelope; the polynomial-loss sandwich is sufficient to derive it for all budgets. [Logarithmic limit](../proofs/QueryExponentLimit.lean)

The 26-module clean query replay returned 35 standard-axiom reports, 62 linter or deprecation warnings, and no errors or placeholder axioms. The appended independent rational check agrees with literal optimal decision trees for uniform two-bit OR through four copies and verifies 1,728 budget-versus-discount inequalities through sixteen copies. Its one-copy value is max(3/4,(h+h²)/2); the switch occurs at h=(√7−1)/2. [Executable check](../checks/check_query_exponent.py)
