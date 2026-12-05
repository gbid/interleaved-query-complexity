"""Exact iid fair-majority dynamic program for all budgets through ten copies."""
from fractions import Fraction
from functools import cache
from math import comb


@cache
def optimal(fresh, single, split, remaining):
    guess = Fraction(1, 2) ** (fresh + split) * Fraction(3, 4) ** single
    if not remaining:
        return guess
    options = [guess]
    if fresh:
        options.append(optimal(fresh - 1, single + 1, split, remaining - 1))
    if single:
        matched = optimal(fresh, single - 1, split, remaining - 1)
        disagreed = optimal(fresh, single - 1, split + 1, remaining - 1)
        options.append((matched + disagreed) / 2)
    if split:
        options.append(optimal(fresh, single, split - 1, remaining - 1))
    return max(options)


checks = 0
for n in range(1, 11):
    for k in range(3 * n + 1):
        error = 1 - optimal(n, 0, 0, k)
        tail = sum(Fraction(comb(n, b), 2**n) for b in range(n + 1) if b + 2*n > k)
        assert tail / 4 <= error <= tail, (n, k, error, tail)
        checks += 1
print(f"Verified the fair-majority tail sandwich at {checks} exact optimal physical budgets.")
