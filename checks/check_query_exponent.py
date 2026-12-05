"""Exact small-instance check for uniform two-bit OR, including adaptive queries."""
from fractions import Fraction
from functools import cache
from itertools import product


@cache
def optimum(untouched, one_zero, budget):
    stop = Fraction(3, 4) ** untouched * Fraction(1, 2) ** one_zero
    if budget == 0:
        return stop
    best = stop
    if untouched:
        first_one = optimum(untouched - 1, one_zero, budget - 1)
        first_zero = optimum(untouched - 1, one_zero + 1, budget - 1)
        best = max(best, (first_one + first_zero) / 2)
    if one_zero:
        best = max(best, optimum(untouched, one_zero - 1, budget - 1))
    return best


@cache
def literal(pattern, budget):
    possible_outputs = {}
    open_bits = [i for i, bit in enumerate(pattern) if bit == 2]
    for fill in product((0, 1), repeat=len(open_bits)):
        word = list(pattern)
        for i, bit in zip(open_bits, fill):
            word[i] = bit
        vector = tuple(word[i] | word[i + 1] for i in range(0, len(word), 2))
        possible_outputs[vector] = possible_outputs.get(vector, 0) + 1
    best = Fraction(max(possible_outputs.values()), 2 ** len(open_bits))
    if budget:
        for i in open_bits:
            branches = [literal(pattern[:i] + (bit,) + pattern[i + 1:], budget - 1)
                        for bit in (0, 1)]
            best = max(best, sum(branches) / 2)
    return best


def policies(available):
    yield 0
    yield 1
    for bit in available:
        remaining = tuple(i for i in available if i != bit)
        children = tuple(policies(remaining))
        for zero, one in product(children, repeat=2):
            yield bit, zero, one


def score(tree, bits, h):
    depth = 0
    while isinstance(tree, tuple):
        bit, zero, one = tree
        tree = one if bits[bit] else zero
        depth += 1
    return h ** depth * (tree == (bits[0] | bits[1]))


def adversarial_prices():
    inputs = tuple(product((0, 1), repeat=2))
    catalog = tuple(policies((0, 1)))
    assert len(catalog) == 74
    discounts = {Fraction(i, 60) for i in range(61)}
    for h in discounts:
        if h <= Fraction(2, 3):
            mass00 = target = Fraction(1, 2)
            lottery = [(Fraction(1, 2), 0), (Fraction(1, 2), 1)]
        else:
            mass00 = target = h / (2 - h)
            short = (1 - h) / (2 - h)
            lottery = []
            for bit in (0, 1):
                lottery.append((short / 2, (bit, 0, 1)))
                lottery.append(((1 - short) / 2, (bit, (1 - bit, 0, 1), 1)))
        prior = (mass00, (1 - mass00) / 2, (1 - mass00) / 2, 0)
        assert all(sum(mass * score(tree, bits, h) for mass, bits in zip(prior, inputs))
                   <= target for tree in catalog)
        assert min(sum(weight * score(tree, bits, h) for weight, tree in lottery)
                   for bits in inputs) == target
    return len(discounts) * len(catalog)


def main():
    for n in range(1, 5):
        for budget in range(2 * n + 1):
            assert literal((2,) * (2 * n), budget) == optimum(n, 0, budget)
    tested = 0
    for n in range(1, 17):
        for budget in range(2 * n + 1):
            value = optimum(n, 0, budget)
            for h in (Fraction(1, 4), Fraction(2, 3), Fraction(4, 5),
                      Fraction(5, 6), Fraction(9, 10), Fraction(1)):
                discounted = max(Fraction(3, 4), (h + h * h) / 2)
                assert value * h ** budget <= discounted ** n
                tested += 1
    price_checks = adversarial_prices()
    print(f"{price_checks} worst-input OR tree-versus-prior checks passed.")
    print(f"Literal and compressed OR programs agree through four copies; "
          f"{tested} exact discounted budget inequalities passed.")


if __name__ == "__main__":
    main()
